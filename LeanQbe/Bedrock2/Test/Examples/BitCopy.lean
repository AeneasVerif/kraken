module

public import LeanQbe.Bedrock2.SemanticsLemmas
import LeanQbe.Bedrock2.Notation
meta import LeanQbe.Bedrock2.CPrinter

@[expose] public section

open Std Std.ExtHashMap

namespace LeanQbe.Bedrock2.Test.Examples

def bitcopy_store := bedrock2:(fn bitcopy_store() -> (r) {
  stackalloc 8 as x {
    store8(x, 0);
    i = 0;
    b = 1;
    while b {
      if x & b { i = i | b };
      b = b << 1
    };
    store8(i, 15);
    r = load8(x)
  }
})

private theorem bitcopy_step {w : Nat} (hw : w = 32 ∨ w = 64) (a bv : BitVec w)
    (hb : bv &&& (bv - 1) = 0) (hnz : bv ≠ 0) :
    (bv <<< 1) &&& ((bv <<< 1) - 1) = 0 ∧
    (a &&& bv ≠ 0 → (a &&& (bv - 1)) ||| bv = a &&& ((bv <<< 1) - 1)) ∧
    (a &&& bv = 0 → a &&& (bv - 1) = a &&& ((bv <<< 1) - 1)) := by
  have hwPos : 0 < w := by rcases hw with rfl | rfl <;> omega
  have h1Mod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hbv1 : (1 : BitVec w).toNat = 1 := by simp [h1Mod]
  have hpow : ∃ k < w, bv = 1#w <<< k := by
    suffices ∀ n : Nat, 0 < n → n &&& (n - 1) = 0 → ∃ k, n = 2 ^ k by
      have hbvPos : 0 < bv.toNat :=
        Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
      have h1le : (1 : BitVec w) ≤ bv := BitVec.le_def.2 (by rw [hbv1]; exact hbvPos)
      have hbNat := congrArg BitVec.toNat hb
      rw [BitVec.toNat_and, BitVec.toNat_sub_of_le h1le, hbv1,
        show (0 : BitVec w).toNat = 0 from rfl] at hbNat
      obtain ⟨k, hk⟩ := this bv.toNat hbvPos hbNat
      have hkw : k < w := Nat.lt_of_not_ge fun hge =>
        absurd (Nat.lt_of_lt_of_le (hk ▸ bv.isLt) (Nat.pow_le_pow_right (by omega) hge))
          (Nat.lt_irrefl _)
      refine ⟨k, hkw, BitVec.eq_of_toNat_eq ?_⟩
      simp [hk, h1Mod, Nat.one_shiftLeft,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hkw)]
    intro n hnPos hAnd
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let m := n / 2
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hmPos : 0 < m := by omega
        have h1 : n = 2 * m := by omega
        have h2 : n - 1 = 2 * (m - 1) + 1 := by omega
        have hmAnd : m &&& (m - 1) = 0 := by
          rw [h2, h1] at hAnd
          have h3 := congrArg (· >>> 1) hAnd
          rw [Nat.shiftRight_and_distrib] at h3
          have ha : (2 * m) >>> 1 = m := by omega
          have hb' : (2 * (m - 1) + 1) >>> 1 = m - 1 := by omega
          simpa [ha, hb'] using h3
        obtain ⟨k, hk⟩ := ih m (by omega) hmPos hmAnd
        exact ⟨k + 1, by rw [h1, hk, Nat.pow_succ]; omega⟩
      · by_cases hm0 : m = 0
        · exact ⟨0, by omega⟩
        · have h1 : n = 2 * m + 1 := by omega
          have h2 : n - 1 = 2 * m := by omega
          rw [h2, h1] at hAnd
          have h3 := congrArg (· >>> 1) hAnd
          rw [Nat.shiftRight_and_distrib] at h3
          have ha : (2 * m + 1) >>> 1 = m := by omega
          have hb' : (2 * m) >>> 1 = m := by omega
          rw [ha, hb', Nat.and_self] at h3
          omega
  obtain ⟨k, hkw, rfl⟩ := hpow
  have h2k : (1#w <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1Mod, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hkw)]
  have hbit : ∀ i (hi : i < w), (1#w <<< k)[i] = decide (i = k) := by
    intro i hi
    rw [BitVec.getElem_eq_testBit_toNat, h2k, Nat.testBit_two_pow]
    by_cases hik : i = k <;> simp [hik] <;> omega
  have hsub1 : ∀ i (hi : i < w), (1#w <<< k - 1)[i] = decide (i < k) := by
    intro i hi
    have h1le : (1 : BitVec w) ≤ 1#w <<< k := by
      rw [BitVec.le_def, h2k, hbv1]; exact Nat.one_le_two_pow
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_sub_of_le h1le, h2k, hbv1]
    simp [Nat.testBit_two_pow_sub_one]
  have hshl : ∀ i (hi : i < w), ((1#w <<< k) <<< 1)[i] = decide (i = k + 1) := by
    intro i hi
    rw [← BitVec.shiftLeft_add, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, h1Mod, Nat.one_shiftLeft]
    by_cases hkw1 : k + 1 < w
    · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hkw1), Nat.testBit_two_pow]
      by_cases hik : i = k + 1 <;> simp [hik] <;> omega
    · have hkEq : k + 1 = w := by omega
      rw [hkEq, Nat.mod_self, Nat.zero_testBit]
      simp [show i ≠ w by omega]
  have hshlSub1 : ∀ i (hi : i < w), ((1#w <<< k) <<< 1 - 1)[i] = decide (i < k + 1) := by
    intro i hi
    by_cases hkw1 : k + 1 < w
    · have hlt : 2 ^ (k + 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega : 1 < 2) hkw1
      have h1le : (1 : BitVec w) ≤ 1#w <<< (k + 1) := by
        rw [BitVec.le_def, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          h1Mod, Nat.one_shiftLeft, Nat.mod_eq_of_lt hlt, hbv1]
        exact Nat.one_le_two_pow
      rw [← BitVec.shiftLeft_add, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_sub_of_le h1le,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1Mod, Nat.one_shiftLeft, Nat.mod_eq_of_lt hlt,
        hbv1]
      simp [Nat.testBit_two_pow_sub_one]
    · have hkEq : k + 1 = w := by omega
      have h0 : (1#w <<< k) <<< 1 = 0 := by
        ext j hj; simp [hshl j hj, hkEq, show j ≠ w by omega]
      rw [h0]
      simp [BitVec.neg_one_eq_allOnes, hi, hkEq]
  refine ⟨?_, ?_, ?_⟩
  · ext i hi
    simp only [BitVec.getElem_and, hshl i hi, hshlSub1 i hi]
    by_cases hie : i = k + 1 <;> simp [hie, show ¬(k + 1 < k + 1) by omega]
  · intro hnz'
    have hak : a[k] = true := Classical.byContradiction fun hfalse => hnz' <| by
      ext i hi
      simp only [BitVec.getElem_and, hbit i hi]
      by_cases hik : i = k <;> simp_all
    ext i hi
    simp only [show (↑(1 : Nat) : BitVec w) = 1 from rfl, BitVec.getElem_or, BitVec.getElem_and]
    rw [hsub1 i hi, hbit i hi, hshlSub1 i hi]
    by_cases hik : i < k
    · simp [hik, show i ≠ k by omega, show i < k + 1 by omega]
    · by_cases hie : i = k
      · subst hie; simp [hak]
      · simp [hik, hie, show ¬(i < k + 1) by omega]
  · intro hz'
    have hak : a[k] = false := by
      have := congrArg (·[k]) hz'
      simpa [hbit k hkw] using this
    ext i hi
    simp only [show (↑(1 : Nat) : BitVec w) = 1 from rfl, BitVec.getElem_and]
    rw [hsub1 i hi, hshlSub1 i hi]
    by_cases hik : i < k
    · simp [hik, show i < k + 1 by omega]
    · by_cases hie : i = k
      · subst hie; simp [hak]
      · simp [hik, show ¬(i < k + 1) by omega]

theorem bitcopy_store_ok {w : Nat} (hw : w = 32 ∨ w = 64) {ext : ExtSpec w} {e : Env}
    {B : Nat} (hB : 8 ≤ B) (he : e.lookup bitcopy_store.1 = some bitcopy_store.2)
    {t : Trace w} {m : Mem w} :
    call ext e B bitcopy_store.1 t m [] fun t' m' rets => t' = t ∧ m' = m ∧ rets = [15] := by
  refine call.of_body he (putManyZip_nil _) ?_
  refine Exec.stackalloc_cps hB fun a _ mC ⟨bs, hbs, hlen, _⟩ hsplit => ?_
  subst hbs
  have h8 : AccessSize.eight.bytes ≤ 2 ^ w := by obtain rfl | rfl := hw <;> decide
  have hshamt : shamt (1#w) = 1 := by obtain rfl | rfl := hw <;> decide
  have hC : mC =⋆ Eq (bs.At a) ⋆ Eq m := by rwa [split_iff_sep, sep_comm] at hsplit
  refine Exec.seq_cps (Exec.store_sep (a := a) (v := .ofInt w 0) (by simp [Expr.eval]) rfl hC hlen
    h8 fun m1 hm1 => ?_)
  refine Exec.seq_cps (Exec.set_cps rfl (Exec.seq_cps (Exec.set_cps rfl (Exec.seq_cps ?_))))
  refine Exec.while_wf (Measure := Nat) (lt := (· < ·)) Nat.lt_wfRel.wf
    (fun v t' m' l' => ∃ k ≤ w, v = w - k ∧ t = t' ∧ m1 = m' ∧ l'["x"]? = some a ∧
      l'["b"]? = some (1#w <<< k) ∧ (1#w <<< k) &&& ((1#w <<< k) - 1) = 0 ∧
      l'["i"]? = some (a &&& ((1#w <<< k) - 1)))
    w ⟨0, by omega, rfl, rfl, rfl, by simp, by simp,
      by obtain rfl | rfl := hw <;> decide, by simp⟩ ?_
  rintro _ _ _ l' ⟨k, hk, rfl, rfl, rfl, hx, hb, hpow, hi⟩
  refine ⟨1#w <<< k, by simp [Expr.eval, hb], fun hnz => ?_, fun hz => ?_⟩
  · have hkw : k < w := by
      refine Nat.lt_of_le_of_ne hk ?_
      rintro rfl
      exact hnz (by obtain rfl | rfl := hw <;> decide)
    obtain ⟨hpow', hset, hskip⟩ := bitcopy_step hw a (1#w <<< k) hpow hnz
    refine Exec.seq_cps (Exec.weaken (post1 := fun t'' m'' l'' => t = t'' ∧ m1 = m'' ∧
      l''["x"]? = some a ∧ l''["b"]? = some (1#w <<< k) ∧
      l''["i"]? = some (a &&& (((1#w <<< k) <<< 1) - 1))) ?_ ?_)
    · refine Exec.cond_cps (v := a &&& (1#w <<< k)) (by simp [Expr.eval, interpBinop, hx, hb])
        (fun hand => Exec.set_cps (by simp [Expr.eval, interpBinop, hi, hb]; rfl)
          ⟨rfl, rfl, by simp [hx], by simp [hb], by simpa using hset hand⟩)
        fun hand => .skip _ _ _ _ _ ⟨rfl, rfl, hx, hb, by rwa [← hskip hand]⟩
    · rintro _ _ l'' ⟨rfl, rfl, hx', hb', hi'⟩
      refine Exec.set_cps (v := (1#w <<< k) <<< 1)
        (by simp [Expr.eval, interpBinop, hb', hshamt]) ?_
      rw [← BitVec.shiftLeft_add] at hpow' hi' ⊢
      exact ⟨w - (k + 1), ⟨k + 1, by omega, rfl, rfl, rfl, by simp [hx'], by simp, hpow',
        by simp [hi']⟩, by omega⟩
  · rw [hz, show a &&& (0 - 1) = a by simp [BitVec.neg_one_eq_allOnes]] at hi
    refine Exec.seq_cps (Exec.store_sep (a := a) (v := .ofInt w 15) (by simp [Expr.eval, hi]) rfl
      hm1 (Int.toBytes_length _ _) h8 fun m2 hm2 => ?_)
    have hld := load?_sep (sz := .eight) hm2 (Int.toBytes_length _ _) h8
    simp [AccessSize.bytes, Int.take] at hld
    refine Exec.set_cps (v := 15)
      (by simp [Expr.eval, hx, hld]; obtain rfl | rfl := hw <;> decide) ⟨m, _,
      ⟨_, rfl, Int.toBytes_length _ _, h8⟩, by rw [split_iff_sep, sep_comm]; exact hm2, [15],
      by simp [getMany, bitcopy_store], rfl, rfl, rfl⟩

#guard (cModuleForWidth 32 [bitcopy_store] []).isOk
#guard (cModuleForWidth 64 [bitcopy_store] []).isOk

/-- info: 'LeanQbe.Bedrock2.Test.Examples.bitcopy_store_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bitcopy_store_ok

end LeanQbe.Bedrock2.Test.Examples
