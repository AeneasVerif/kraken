/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# WP Soundness Proofs for Comparison & Negation (`Proofs/BigIntBase2.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
8. `bi_cmp_pool_mag` (`bi_cmp_pool_mag_wp`)
9. `bi_cmp` (`bi_cmp_wp`)
10. `bi_neg` (`bi_neg_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC

/-! ## Private Pure Helpers -/

private theorem list_getD_eq_getElem2 {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem bv64_hdr_decode2 {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1#64) = BitVec.ofNat 64 neg ∧
    (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  unfold biMaxLimbs at hn
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : (2 * n + neg) &&& 1 = (2 * n + neg) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * n + neg) 1]
    rw [h1]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega

private theorem bv64_idx_of_handle2 {h : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 58)
    (hh : h = BitVec.ofNat 64 (2 * (idx + 1))) :
    ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
    ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
  have h1 : (h >>> (1 : Nat)).toNat = idx + 1 := by
    rw [hh, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
    rw [BitVec.toNat_sub, h1, show (1#64).toNat = 1 from rfl]; omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), h2⟩

private theorem bv64_handle_of_idx2 {len : Nat} (hlen : len < 2 ^ 58) :
    let h := (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat)
    h = BitVec.ofNat 64 (2 * (len + 1)) ∧
    h ≠ 0#64 ∧
    (h &&& 1#64) = 0#64 ∧
    (h >>> (1 : Nat)).toNat - 1 = len := by
  dsimp only
  have heq : (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat) = BitVec.ofNat 64 (2 * (len + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat (heq.symm.trans h0)
    rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [heq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h1 : (2 * (len + 1)) &&& 1 = (2 * (len + 1)) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * (len + 1)) 1]
    rw [h1]; omega
  · rw [heq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]; omega

private theorem bv64_shl1_or_neg2 {n : Nat} {neg : BitVec 64}
    (hn : n < biMaxLimbs) (hneg : neg = 0#64 ∨ neg = 1#64) :
    (BitVec.ofNat 64 n <<< (1 : Nat)) ||| neg = BitVec.ofNat 64 (2 * n + neg.toNat) := by
  unfold biMaxLimbs at hn
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega)]
  rcases hneg with rfl | rfl
  · simp
  · rw [show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    | succ j =>
      have hb1 : (1 : Nat).testBit (j + 1) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ≤ 2 ^ (j + 1) := by
          have := Nat.two_pow_pos j; rw [Nat.pow_succ]; omega
        rw [Nat.div_eq_of_lt (by omega)]
      rw [hb1, Bool.or_false]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ (by decide), show (2 * n + 1) / 2 = n by omega]

private theorem bv64_ptr_add_mul8_one2 (p : BitVec 64) {k : Nat} (hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 + 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64)]
  omega

private theorem bv64_ptr_add_off8_2 (p : BitVec 64) {k n : Nat}
    (hk : k < 2 ^ 58) (hn : n < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * n) =
      p + BitVec.ofNat 64 (8 * (k + n)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * k + 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (k + n) < 2 ^ 64)]
  omega

private theorem bv64_add_one_add2 {k n : Nat} (hk : k < 2 ^ 58) (hn : n < 2 ^ 58) :
    BitVec.ofNat 64 k + 1#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (k + 1 + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k + 1 + n < 2 ^ 64)]

private theorem promoted_mag_lt_of_limbs_lt {st : PoolState} {za zb : Int} {ha hb : BitVec 64}
    (hdenA : BigInt.Denotes st ha za) (hdenB : BigInt.Denotes st hb zb)
    (hniA : ¬ isInlineInt za) (hniB : ¬ isInlineInt zb)
    (hlt : biLimbs za < biLimbs zb) :
    za.natAbs < zb.natAbs := by
  rcases hdenA with ⟨hi, _⟩ | ⟨_, _, _, _, _, _, _, _, hvalA, _⟩
  · exact absurd hi hniA
  · rcases hdenB with ⟨hi, _⟩ | ⟨_, _, _, hlenB, hnb1, _, _, _, hvalB, htopB⟩
    · exact absurd hi hniB
    · let idxb := (hb >>> (1 : Nat)).toNat - 1
      let nb := biLimbs zb
      have hltLen : idxb + 1 + nb ≤ st.limbs.length := by
        have hget : st.limbs.getD (idxb + nb) 0#64 ≠ 0#64 := htopB
        by_cases h : idxb + nb < st.limbs.length
        · omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
          exact absurd rfl hget
      have hsubB : ((st.limbs.drop (idxb + 1)).take nb).length = nb := by
        simp [List.length_take, List.length_drop]; omega
      have hneNil : (st.limbs.drop (idxb + 1)).take nb ≠ [] := by
        intro h; rw [h] at hsubB; simp at hsubB; omega
      have hlast : ((st.limbs.drop (idxb + 1)).take nb).getLast hneNil ≠ 0#64 := by
        rw [List.getLast_eq_getElem]
        simp only [List.getElem_take, List.getElem_drop, hsubB]
        have heq : st.limbs[idxb + 1 + (nb - 1)]'(by omega) = st.limbs[idxb + nb]'(by omega) := by
          congr 1; omega
        rw [heq, ← list_getD_eq_getElem2 st.limbs (by omega) 0#64]
        exact htopB
      have hlb : 2 ^ (64 * (nb - 1)) ≤ zb.natAbs := by
        have hvalB' : limbsVal ((st.limbs.drop (idxb + 1)).take nb) = zb.natAbs := hvalB
        rw [← hvalB']
        simpa [hsubB] using limbsVal_ge_pow_of_nonzero_last hneNil hlast
      have hub : za.natAbs < 2 ^ (64 * biLimbs za) := by
        rw [← hvalA]; exact limbsVal_take_lt_pow _ _
      have hpow : 2 ^ (64 * biLimbs za) ≤ 2 ^ (64 * (nb - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le hub (Nat.le_trans hpow hlb)

private theorem cmpInt64_of_same_sign {za zb : Int} (hsgn : (za < 0) ↔ (zb < 0)) :
    cmpInt64 za zb =
      if za < 0 then 0#64 - cmpResult64 za.natAbs zb.natAbs
      else cmpResult64 za.natAbs zb.natAbs := by
  unfold cmpInt64 cmpResult64
  by_cases ha : za < 0
  · have hb : zb < 0 := hsgn.mp ha
    simp only [ha, ↓reduceIte]
    by_cases h1 : za.natAbs < zb.natAbs
    · have h2 : zb < za := by omega
      have h3 : ¬ za < zb := by omega
      simp only [h1, h2, h3, ↓reduceIte]; decide
    · by_cases h2 : zb.natAbs < za.natAbs
      · have h3 : za < zb := by omega
        simp only [h1, h2, h3, ↓reduceIte]; decide
      · have h3 : za = zb := by omega
        subst h3
        simp [Int.lt_irrefl, Nat.lt_irrefl]
  · have hb : ¬ zb < 0 := fun h => ha (hsgn.mpr h)
    simp only [ha, ↓reduceIte]
    by_cases h1 : za.natAbs < zb.natAbs
    · have h2 : za < zb := by omega
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : zb.natAbs < za.natAbs
      · have h3 : zb < za := by omega
        have h4 : ¬ za < zb := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      · have h3 : za = zb := by omega
        subst h3
        simp [Int.lt_irrefl, Nat.lt_irrefl]

/-! ## 8. `bi_cmp_pool_mag_wp` -/

private theorem cmpLimbsFixed_step_eq {a b : List (BitVec 64)} {k : Nat}
    (ha : k < a.length) (hb : k < b.length)
    (hnlt : ¬ a[k] < b[k]) (hngt : ¬ b[k] < a[k]) :
    cmpLimbsFixed a b (k + 1) = cmpLimbsFixed a b k := by
  conv => lhs; unfold cmpLimbsFixed
  simp only [getElem!_pos a k ha, getElem!_pos b k hb, hnlt, hngt, ↓reduceIte]

private structure CmpPoolMagInv (m : Mem 64) (aSlice bSlice : List (BitVec 64)) (n : Nat)
    (s : Tup Val [i64]) (m' : Mem 64) : Prop where
  mem : m' = m
  le : s.1.toNat ≤ n
  cmpEq : cmpLimbsFixed aSlice bSlice s.1.toNat = cmpLimbsFixed aSlice bSlice n

public section

theorem bi_cmp_pool_mag_wp (Γ : Env) :
    ∀ xs m Q X, biCmpPoolMagSpec xs m Q X → Func.wp Γ bi_cmp_pool_mag.body xs m Q X := by
  rintro ⟨limbsPtr, offA, offB, n, ⟨⟩⟩ m Q X ⟨limbs, R, hlt58, haLe, hbLe, hm, hQ⟩
  let aSlice := (limbs.drop offA.toNat).take n.toNat
  let bSlice := (limbs.drop offB.toNat).take n.toNat
  have haLen : aSlice.length = n.toNat := by
    simp [aSlice, List.length_take, List.length_drop]; omega
  have hbLen : bSlice.length = n.toNat := by
    simp [bSlice, List.length_take, List.length_drop]; omega
  have haTk : aSlice.take n.toNat = aSlice := List.take_of_length_le (by omega)
  have hbTk : bSlice.take n.toNat = bSlice := List.take_of_length_le (by omega)
  obtain ⟨hm1, hz, hp1⟩ := cmpLimbsFixed_spec aSlice bSlice n.toNat (by omega) (by omega)
  rw [haTk, hbTk] at hm1 hz hp1
  have hcases := cmpResult64_cases hm1 hz hp1
  dsimp only [Func.wp, bi_cmp_pool_mag, bi_cmp_pool_mag_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv (CmpPoolMagInv m aSlice bSlice n.toNat) (fun (i, ()) _ => i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
    · fsteps
      ftactic => exact ⟨rfl, Nat.le_refl _, rfl⟩
    · ftactic =>
        rcases hi with ⟨rfl, hle, hcmp⟩
        dsimp only at hle hcmp
        have hle' : i.toNat ≤ n.toNat := hle
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              have hik : i.toNat - 1 < n.toNat :=
                Nat.lt_of_lt_of_le (Nat.sub_lt hi0 Nat.one_pos) hle'
              have hikA : i.toNat - 1 < aSlice.length := by rw [haLen]; exact hik
              have hikB : i.toNat - 1 < bSlice.length := by rw [hbLen]; exact hik
              have hceA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offA.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hceB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offB.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hbA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceA]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) haLe
              have hbB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceB]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) hbLe
              have hlt : aSlice[i.toNat - 1]'hikA < bSlice[i.toNat - 1]'hikB := by
                have hc : (limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA).toNat <
                  (limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB).toNat := by
                  assumption
                have hA : limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA = aSlice[i.toNat - 1]'hikA := by
                  simp only [aSlice, List.getElem_take, List.getElem_drop]; congr 1
                have hB : limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB = bSlice[i.toNat - 1]'hikB := by
                  simp only [bSlice, List.getElem_take, List.getElem_drop]; congr 1
                rw [hA, hB] at hc; exact BitVec.lt_def.mpr hc
              have hc : cmpLimbsFixed aSlice bSlice i.toNat = -1 := by
                have hik1 : i.toNat - 1 + 1 = i.toNat := Nat.sub_add_cancel hi0
                rw [← hik1]; unfold cmpLimbsFixed
                simp only [getElem!_pos aSlice (i.toNat - 1) hikA,
                  getElem!_pos bSlice (i.toNat - 1) hikB, hlt, ↓reduceIte]
              change Q (BitVec.signExtend 64 (-1 : BitVec 32), ()) _
              rw [show BitVec.signExtend 64 (-1 : BitVec 32) = -1#64 from by decide]
              rw [hcases.1 (hcmp.symm.trans hc)]
              exact hQ
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              have hik : i.toNat - 1 < n.toNat :=
                Nat.lt_of_lt_of_le (Nat.sub_lt hi0 Nat.one_pos) hle'
              have hikA : i.toNat - 1 < aSlice.length := by rw [haLen]; exact hik
              have hikB : i.toNat - 1 < bSlice.length := by rw [hbLen]; exact hik
              have hceA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offA.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hceB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offB.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hbA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceA]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) haLe
              have hbB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceB]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) hbLe
              have hgt : bSlice[i.toNat - 1]'hikB < aSlice[i.toNat - 1]'hikA := by
                have hc : (limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB).toNat <
                  (limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA).toNat := by
                  assumption
                have hA : limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA = aSlice[i.toNat - 1]'hikA := by
                  simp only [aSlice, List.getElem_take, List.getElem_drop]; congr 1
                have hB : limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB = bSlice[i.toNat - 1]'hikB := by
                  simp only [bSlice, List.getElem_take, List.getElem_drop]; congr 1
                rw [hA, hB] at hc; exact BitVec.lt_def.mpr hc
              have hnlt : ¬ aSlice[i.toNat - 1]'hikA < bSlice[i.toNat - 1]'hikB := fun h =>
                Nat.lt_asymm (BitVec.lt_def.mp hgt) (BitVec.lt_def.mp h)
              have hc : cmpLimbsFixed aSlice bSlice i.toNat = 1 := by
                have hik1 : i.toNat - 1 + 1 = i.toNat := Nat.sub_add_cancel hi0
                rw [← hik1]; unfold cmpLimbsFixed
                simp only [getElem!_pos aSlice (i.toNat - 1) hikA,
                  getElem!_pos bSlice (i.toNat - 1) hikB, hnlt, hgt, ↓reduceIte]
              change Q (1#64, ()) _
              rw [hcases.2.1 (hcmp.symm.trans hc)]
              exact hQ
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
              have := i.isLt
              clear hm1 hz hp1 hcases hcmp ih; omega
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              have hik : i.toNat - 1 < n.toNat :=
                Nat.lt_of_lt_of_le (Nat.sub_lt hi0 Nat.one_pos) hle'
              have hikA : i.toNat - 1 < aSlice.length := by rw [haLen]; exact hik
              have hikB : i.toNat - 1 < bSlice.length := by rw [hbLen]; exact hik
              have hsub : (i - 1).toNat = i.toNat - 1 := by
                rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
                have := i.isLt; clear hm1 hz hp1 hcases hcmp ih; omega
              have hceA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offA.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hceB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 = offB.toNat + (i.toNat - 1) := by
                clear hm1 hz hp1 hcases hcmp ih; omega
              have hbA : (offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceA]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) haLe
              have hbB : (offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8 < limbs.length := by
                rw [hceB]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik _) hbLe
              have hA : limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA = aSlice[i.toNat - 1]'hikA := by
                simp only [aSlice, List.getElem_take, List.getElem_drop]; congr 1
              have hB : limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB = bSlice[i.toNat - 1]'hikB := by
                simp only [bSlice, List.getElem_take, List.getElem_drop]; congr 1
              have hnlt : ¬ aSlice[i.toNat - 1]'hikA < bSlice[i.toNat - 1]'hikB := by
                have hc : ¬ (limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA).toNat <
                  (limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB).toNat := by
                  assumption
                rw [hA, hB] at hc; exact fun h => hc (BitVec.lt_def.mp h)
              have hngt : ¬ bSlice[i.toNat - 1]'hikB < aSlice[i.toNat - 1]'hikA := by
                have hc : ¬ (limbs[(offB.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbB).toNat <
                  (limbs[(offA.toNat + (2 ^ 64 - 1 % 2 ^ 64 + i.toNat)) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'hbA).toNat := by
                  assumption
                rw [hA, hB] at hc; exact fun h => hc (BitVec.lt_def.mp h)
              have hstep : cmpLimbsFixed aSlice bSlice i.toNat =
                  cmpLimbsFixed aSlice bSlice (i.toNat - 1) := by
                have h := cmpLimbsFixed_step_eq hikA hikB hnlt hngt
                have hik1 : i.toNat - 1 + 1 = i.toNat := Nat.sub_add_cancel hi0
                exact (congrArg (cmpLimbsFixed aSlice bSlice) hik1.symm).trans h
              refine ⟨rfl, ?_, ?_⟩
              · change (i - 1).toNat ≤ n.toNat; rw [hsub]; exact Nat.le_of_lt hik
              · change cmpLimbsFixed aSlice bSlice (i - 1).toNat =
                  cmpLimbsFixed aSlice bSlice n.toNat
                rw [hsub, ← hstep, hcmp]
          · ftactic =>
              have hi0 : i.toNat = 0 := by
                have hc : ¬ 0 < i.toNat := by assumption
                exact Nat.eq_zero_of_not_pos hc
              have hc : cmpLimbsFixed aSlice bSlice n.toNat = 0 := by
                rw [← hcmp, hi0]; rfl
              change Q (0#64, ()) _
              rw [hcases.2.2 hc]
              exact hQ

/-! ## 9. `bi_cmp_wp` -/

theorem bi_cmp_wp (Γ : Env) (hMag : Γ.Has "bi_cmp_pool_mag" biCmpPoolMagSpec) :
    ∀ xs m Q X, biCmpSpec xs m Q X → Func.wp Γ bi_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hdenA, hdenB, hm, hQ⟩
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  unfold Func.wp bi_cmp bi_cmp_body
  wp_unfold
  constructor
  · intro hab
    have hzeq : za = zb := BigInt.Denotes.eq_unique hdenA (by rwa [← hab] at hdenB)
    subst hzeq
    simpa [cmpInt64] using hQ
  · intro habNe
    -- `if (ai != 0 && bi != 0) { ... return ... }` jumps to promoted block (`ts := []`) otherwise
    refine wp_join_group (ts := []) (fun _ m' => m' = m ∧
        ¬ ((a &&& 1#64) ≠ 0#64 ∧ (b &&& 1#64) ≠ 0#64)) ?_ ?_
    · rintro _ ⟨⟩ m1 ⟨hm1, hNotBoth⟩
      subst m1
      dsimp only [Blocks.get_here]
      unfold BiPool.At BiPool.LimbsAt at hm
      sym =>
        fsteps
        · ftactic =>
              have haOdd : (a &&& 1#64) ≠ 0#64 := by bv_omega
              have hbEv : (b &&& 1#64) = 0#64 := by
                by_cases h : (b &&& 1#64) = 0#64
                · exact h
                · exact absurd ⟨haOdd, h⟩ hNotBoth
              have hiA : isInlineInt za := (BigInt.Denotes.inline_iff hdenA).mp haOdd
              have hniB : ¬ isInlineInt zb := fun hi => by
                have := BigInt.Denotes.and1_eq_one_of_inline hdenB hi
                rw [hbEv] at this; exact absurd this (by decide)
              rcases hdenB with ⟨hi, _⟩ | ⟨_, _, _, hlenB, _, hnmB, hbvB, hhdrB, _, _⟩
              · exact absurd hi hniB
              · let idxb := (b >>> (1 : Nat)).toNat - 1
                have ⟨_, hidxbTN⟩ := bv64_idx_of_handle2 (idx := idxb) (by omega) hbvB
                have hmulB : (((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idxb := by
                  rw [bv64_mul8_div8 (by omega), hidxbTN]
                have hboundB : (((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
                  rw [hmulB]; omega
                have hgetB : st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB =
                    BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) := by
                  rw [← list_getD_eq_getElem2 st.limbs hboundB 0#64, hmulB]; exact hhdrB
                have hdecB := (bv64_hdr_decode2 (neg := if zb < 0 then 1 else 0) hnmB
                  (by by_cases h : zb < 0 <;> simp [h])).1
                sym =>
                  fsteps
                  · ftactic =>
                      have hne0 :
                          (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB &&&
                          1#64) ≠ 0#64 := by assumption
                      rw [hgetB, hdecB] at hne0
                      have hzbNeg : zb < 0 := by
                        by_cases h : zb < 0
                        · exact h
                        · simp only [h, ↓reduceIte] at hne0; exact absurd rfl hne0
                      unfold isInlineInt at hiA hniB
                      have hgt : zb < za := by omega
                      have hnotLt : ¬ za < zb := by omega
                      change Q (1#64, ()) m
                      have hcmp : cmpInt64 za zb = 1#64 := by unfold cmpInt64; simp [hnotLt, hgt]
                      rwa [hcmp] at hQ
                  · ftactic =>
                      have heq0 :
                          (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB &&&
                          1#64) = 0#64 := by assumption
                      rw [hgetB, hdecB] at heq0
                      have hzbNn : ¬ zb < 0 := fun h => by
                        simp only [h, ↓reduceIte] at heq0; exact absurd heq0 (by decide)
                      unfold isInlineInt at hiA hniB
                      have hlt : za < zb := by omega
                      change Q (-1#64, ()) m
                      have hcmp : cmpInt64 za zb = -1#64 := by unfold cmpInt64; simp [hlt]
                      rwa [hcmp] at hQ
        · ftactic =>
              have haEv : (a &&& 1#64) = 0#64 := by bv_omega
              have hbOdd : (b &&& 1#64) ≠ 0#64 := by bv_omega
              have hiB : isInlineInt zb := (BigInt.Denotes.inline_iff hdenB).mp hbOdd
              have hniA : ¬ isInlineInt za := fun hi => by
                have := BigInt.Denotes.and1_eq_one_of_inline hdenA hi
                rw [haEv] at this; exact absurd this (by decide)
              rcases hdenA with ⟨hi, _⟩ | ⟨_, _, _, hlenA, _, hnmA, hbvA, hhdrA, _, _⟩
              · exact absurd hi hniA
              · let idxa := (a >>> (1 : Nat)).toNat - 1
                have ⟨_, hidxaTN⟩ := bv64_idx_of_handle2 (idx := idxa) (by omega) hbvA
                have hmulA : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idxa := by
                  rw [bv64_mul8_div8 (by omega), hidxaTN]
                have hboundA : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
                  rw [hmulA]; omega
                have hgetA : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA =
                    BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) := by
                  rw [← list_getD_eq_getElem2 st.limbs hboundA 0#64, hmulA]; exact hhdrA
                have hdecA := (bv64_hdr_decode2 (neg := if za < 0 then 1 else 0) hnmA
                  (by by_cases h : za < 0 <;> simp [h])).1
                sym =>
                  fsteps
                  · ftactic =>
                      have hne0 :
                          (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA &&&
                          1#64) ≠ 0#64 := by assumption
                      rw [hgetA, hdecA] at hne0
                      have hzaNeg : za < 0 := by
                        by_cases h : za < 0
                        · exact h
                        · simp only [h, ↓reduceIte] at hne0; exact absurd rfl hne0
                      unfold isInlineInt at hiB hniA
                      have hlt : za < zb := by omega
                      change Q (-1#64, ()) m
                      have hcmp : cmpInt64 za zb = -1#64 := by unfold cmpInt64; simp [hlt]
                      rwa [hcmp] at hQ
                  · ftactic =>
                      have heq0 :
                          (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA &&&
                          1#64) = 0#64 := by assumption
                      rw [hgetA, hdecA] at heq0
                      have hzaNn : ¬ za < 0 := fun h => by
                        simp only [h, ↓reduceIte] at heq0; exact absurd heq0 (by decide)
                      unfold isInlineInt at hiB hniA
                      have hgt : zb < za := by omega
                      have hnotLt : ¬ za < zb := by omega
                      change Q (1#64, ()) m
                      have hcmp : cmpInt64 za zb = 1#64 := by unfold cmpInt64; simp [hnotLt, hgt]
                      rwa [hcmp] at hQ
        · ftactic =>
              have haEv : (a &&& 1#64) = 0#64 := by bv_omega
              have hbEv : (b &&& 1#64) = 0#64 := by bv_omega
              have hniA : ¬ isInlineInt za := fun hi => by
                have := BigInt.Denotes.and1_eq_one_of_inline hdenA hi
                rw [haEv] at this; exact absurd this (by decide)
              have hniB : ¬ isInlineInt zb := fun hi => by
                have := BigInt.Denotes.and1_eq_one_of_inline hdenB hi
                rw [hbEv] at this; exact absurd this (by decide)
              rcases hdenA with ⟨hi, _⟩ | ⟨_, hneA, _, hlenA, hna1, hnmA, hbvA, hhdrA, hvalA, htopA⟩
              · exact absurd hi hniA
              · rcases hdenB with ⟨hi, _⟩ |
                    ⟨_, hneB, _, hlenB, hnb1, hnmB, hbvB, hhdrB, hvalB, htopB⟩
                · exact absurd hi hniB
                · let idxa := (a >>> (1 : Nat)).toNat - 1
                  let idxb := (b >>> (1 : Nat)).toNat - 1
                  have ⟨hidxaBv, hidxaTN⟩ := bv64_idx_of_handle2 (idx := idxa) (by omega) hbvA
                  have ⟨hidxbBv, hidxbTN⟩ := bv64_idx_of_handle2 (idx := idxb) (by omega) hbvB
                  have hmulA : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idxa := by
                    rw [bv64_mul8_div8 (by omega), hidxaTN]
                  have hmulB : (((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idxb := by
                    rw [bv64_mul8_div8 (by omega), hidxbTN]
                  have hboundA :
                      (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
                    rw [hmulA]; omega
                  have hboundB :
                      (((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
                    rw [hmulB]; omega
                  have hgetA : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA =
                      BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) := by
                    rw [← list_getD_eq_getElem2 st.limbs hboundA 0#64, hmulA]; exact hhdrA
                  have hgetB : st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB =
                      BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) := by
                    rw [← list_getD_eq_getElem2 st.limbs hboundB 0#64, hmulB]; exact hhdrB
                  have ⟨hdecASgn, hdecALen⟩ := bv64_hdr_decode2
                    (neg := if za < 0 then 1 else 0) hnmA (by by_cases h : za < 0 <;> simp [h])
                  have ⟨hdecBSgn, hdecBLen⟩ := bv64_hdr_decode2
                    (neg := if zb < 0 then 1 else 0) hnmB (by by_cases h : zb < 0 <;> simp [h])
                  have hdenA' : BigInt.Denotes st a za := Or.inr
                    ⟨hniA, hneA, haEv, hlenA, hna1, hnmA, hbvA, hhdrA, hvalA, htopA⟩
                  have hdenB' : BigInt.Denotes st b zb := Or.inr
                    ⟨hniB, hneB, hbEv, hlenB, hnb1, hnmB, hbvB, hhdrB, hvalB, htopB⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hSgnNe :
                            (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                              &&& 1#64) ≠
                            (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB
                              &&& 1#64) :=
                          by assumption
                        rw [hgetA, hgetB, hdecASgn, hdecBSgn] at hSgnNe
                        sym =>
                          fsteps
                          · ftactic =>
                              have ha1 :
                                  (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                  &&& 1#64) ≠ 0#64 := by assumption
                              rw [hgetA, hdecASgn] at ha1
                              have hzaNeg : za < 0 := by
                                by_cases h : za < 0
                                · exact h
                                · simp only [h, ↓reduceIte] at ha1; exact absurd rfl ha1
                              have hzbNn : ¬ zb < 0 := fun h => by
                                simp only [hzaNeg, h, ↓reduceIte] at hSgnNe
                                exact hSgnNe trivial
                              have hlt : za < zb := by omega
                              change Q (-1#64, ()) m
                              have hcmp : cmpInt64 za zb = -1#64 := by unfold cmpInt64; simp [hlt]
                              rwa [hcmp] at hQ
                          · ftactic =>
                              have ha0 :
                                  (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                  &&& 1#64) = 0#64 := by assumption
                              rw [hgetA, hdecASgn] at ha0
                              have hzaNn : ¬ za < 0 := fun h => by
                                simp only [h, ↓reduceIte] at ha0; exact absurd ha0 (by decide)
                              have hzbNeg : zb < 0 := by
                                by_cases h : zb < 0
                                · exact h
                                · simp only [hzaNn, h, ↓reduceIte] at hSgnNe
                                  exact absurd trivial hSgnNe
                              have hgt : zb < za := by omega
                              have hnotLt : ¬ za < zb := by omega
                              change Q (1#64, ()) m
                              have hcmp : cmpInt64 za zb = 1#64 := by
                                unfold cmpInt64; simp [hnotLt, hgt]
                              rwa [hcmp] at hQ
                    · ftactic =>
                        have hSgnEq :
                            (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                              &&& 1#64) =
                            (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB
                              &&& 1#64) :=
                          by assumption
                        rw [hgetA, hgetB, hdecASgn, hdecBSgn] at hSgnEq
                        have hSameSgn : (za < 0) ↔ (zb < 0) := by
                          by_cases ha : za < 0 <;> by_cases hb : zb < 0
                          · exact ⟨fun _ => hb, fun _ => ha⟩
                          · simp only [ha, hb, ↓reduceIte] at hSgnEq
                            exact absurd hSgnEq (by decide)
                          · simp only [ha, hb, ↓reduceIte] at hSgnEq
                            exact absurd hSgnEq (by decide)
                          · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
                        refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧
                            mv.1 = cmpResult64 za.natAbs zb.natAbs) ?_ ?_
                        · rintro _ ⟨mc, ⟨⟩⟩ m1 ⟨hm1, rfl⟩
                          subst m1
                          dsimp only [Blocks.get_here]
                          wp_unfold
                          constructor
                          · intro ha1
                            have ha1' :
                                (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                &&& 1#64) ≠ 0#64 := ha1
                            rw [hgetA, hdecASgn] at ha1'
                            have hzaNeg : za < 0 := by
                              by_cases h : za < 0
                              · exact h
                              · simp only [h, ↓reduceIte] at ha1'; exact absurd rfl ha1'
                            have hcmp := cmpInt64_of_same_sign hSameSgn
                            simp only [hzaNeg, ↓reduceIte] at hcmp
                            change Q (0#64 - cmpResult64 za.natAbs zb.natAbs, ()) m
                            rw [← hcmp]; exact hQ
                          · intro ha0
                            have ha0' :
                                (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                &&& 1#64) = 0#64 := ha0
                            rw [hgetA, hdecASgn] at ha0'
                            have hzaNn : ¬ za < 0 := fun h => by
                              simp only [h, ↓reduceIte] at ha0'; exact absurd ha0' (by decide)
                            have hcmp := cmpInt64_of_same_sign hSameSgn
                            simp only [hzaNn, ↓reduceIte] at hcmp
                            rw [← hcmp]; exact hQ
                        · intro J_out hJ_out
                          have hNaTN :
                              (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                              >>> (1 : Nat)).toNat = biLimbs za := by
                            rw [hgetA, hdecALen, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnmA; omega)]
                          have hNbTN :
                              (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundB
                              >>> (1 : Nat)).toNat = biLimbs zb := by
                            rw [hgetB, hdecBLen, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnmB; omega)]
                          sym =>
                            fsteps
                            · ftactic =>
                                have hlt' : (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundA >>> (1 : Nat)).toNat <
                                    (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundB >>> (1 : Nat)).toNat := by
                                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
                                    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                                  assumption
                                have h1 : biLimbs za < biLimbs zb := by rwa [hNaTN, hNbTN] at hlt'
                                have hmagLt :=
                                  promoted_mag_lt_of_limbs_lt hdenA' hdenB' hniA hniB h1
                                refine ⟨rfl, ?_⟩
                                change -1#64 = cmpResult64 za.natAbs zb.natAbs
                                unfold cmpResult64; simp [hmagLt]
                            · ftactic =>
                                have hgt' : (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundB >>> (1 : Nat)).toNat <
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundA >>> (1 : Nat)).toNat := by
                                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
                                    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                                  assumption
                                have h2 : biLimbs zb < biLimbs za := by rwa [hNaTN, hNbTN] at hgt'
                                have hmagGt :=
                                  promoted_mag_lt_of_limbs_lt hdenB' hdenA' hniB hniA h2
                                refine ⟨rfl, ?_⟩
                                change 1#64 = cmpResult64 za.natAbs zb.natAbs
                                unfold cmpResult64
                                have hnot : ¬ za.natAbs < zb.natAbs := by omega
                                simp [hnot, hmagGt]
                            · ftactic =>
                                have hnlt' : ¬ (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundA >>> (1 : Nat)).toNat <
                                    (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundB >>> (1 : Nat)).toNat := by
                                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
                                    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                                  assumption
                                have hngt' : ¬ (st.limbs[(((b >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundB >>> (1 : Nat)).toNat <
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                    8]'hboundA >>> (1 : Nat)).toNat := by
                                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
                                    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                                  assumption
                                have h1 : ¬ biLimbs za < biLimbs zb := by
                                  rwa [hNaTN, hNbTN] at hnlt'
                                have h2 : ¬ biLimbs zb < biLimbs za := by
                                  rwa [hNaTN, hNbTN] at hngt'
                                have hLenEq : biLimbs za = biLimbs zb := by omega
                                refine wp_call_spec hMag ?_
                                dsimp only [vals, Arg.val]
                                have hoffA :
                                    (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat = idxa + 1 := by
                                  rw [BitVec.toNat_add, hidxaTN, show (1#64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have hoffB :
                                    (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat = idxb + 1 := by
                                  rw [BitVec.toNat_add, hidxbTN, show (1#64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                refine ⟨st.limbs,
                                  cell64 pool st.limbsPtr ⋆
                                  cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                                  cell64 (pool + 24#64) st.scratchPtr ⋆
                                  cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                                  array64 st.scratchPtr st.scratch ⋆ R,
                                  hwf2,
                                  by change (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat +
                                      (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                        8]'hboundA >>> (1 : Nat)).toNat ≤ st.limbs.length
                                     rw [hoffA, hNaTN]; omega,
                                  by change (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat +
                                      (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                                        8]'hboundA >>> (1 : Nat)).toNat ≤ st.limbs.length
                                     rw [hoffB, hNaTN, hLenEq]; omega,
                                  by framecalc using hm, ?_⟩
                                dsimp only [wp]
                                apply hJ
                                dsimp only [Blocks.get_here, wp, vals, Arg.val]
                                apply hJ_out
                                refine ⟨rfl, ?_⟩
                                have haV : limbsVal ((st.limbs.drop
                                    (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat).take
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                      >>> (1 : Nat)).toNat) = za.natAbs := by
                                  rw [hoffA, hNaTN]; exact hvalA
                                have hbV : limbsVal ((st.limbs.drop
                                    (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat).take
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                      >>> (1 : Nat)).toNat) = zb.natAbs := by
                                  rw [hoffB, hNaTN, hLenEq]; exact hvalB
                                change cmpResult64
                                  (limbsVal ((st.limbs.drop
                                    (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat).take
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                      >>> (1 : Nat)).toNat))
                                  (limbsVal ((st.limbs.drop
                                    (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat).take
                                    (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hboundA
                                      >>> (1 : Nat)).toNat)) = cmpResult64 za.natAbs zb.natAbs
                                rw [haV, hbV]
    · intro J hJ
      wp_unfold
      constructor
      · intro haOdd
        constructor
        · intro hbOdd
          have haOdd' : (a &&& 1#64) ≠ 0#64 := haOdd
          have hbOdd' : (b &&& 1#64) ≠ 0#64 := hbOdd
          have hiA : isInlineInt za := (BigInt.Denotes.inline_iff hdenA).mp haOdd'
          have hiB : isInlineInt zb := (BigInt.Denotes.inline_iff hdenB).mp hbOdd'
          rcases hdenA with ⟨_, rfl⟩ | ⟨hni, _⟩
          · rcases hdenB with ⟨_, rfl⟩ | ⟨hni, _⟩
            · have hzne : za ≠ zb := fun h => habNe (by rw [h])
              constructor
              · intro hlt
                have h1 : (encodeInline za ^^^ biSignBit).toNat <
                    (encodeInline zb ^^^ biSignBit).toNat := of_decide_eq_true hlt
                have hzaLt : za < zb := (encodeInline_xor_sign_lt hiA hiB).mp h1
                change Q (-1#64, ()) m
                have hcmp : cmpInt64 za zb = -1#64 := by unfold cmpInt64; simp [hzaLt]
                rwa [hcmp] at hQ
              · intro hnlt
                have h1 : ¬ (encodeInline za ^^^ biSignBit).toNat <
                    (encodeInline zb ^^^ biSignBit).toNat := of_decide_eq_false hnlt
                have hnotLt : ¬ za < zb := fun h => h1 ((encodeInline_xor_sign_lt hiA hiB).mpr h)
                have hgt : zb < za := by omega
                change Q (1#64, ()) m
                have hcmp : cmpInt64 za zb = 1#64 := by
                  unfold cmpInt64; simp [hnotLt, hgt]
                rwa [hcmp] at hQ
            · exact absurd hiB hni
          · exact absurd hiA hni
        · intro hb0
          refine hJ () m ⟨rfl, ?_⟩
          rintro ⟨_, hbOdd⟩; exact absurd hb0 hbOdd
      · intro ha0
        refine hJ () m ⟨rfl, ?_⟩
        rintro ⟨haOdd, _⟩; exact absurd ha0 haOdd

/-! ## 10. `bi_neg_wp` -/

theorem bi_neg_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biNegSpec xs m Q X → Func.wp Γ bi_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, za, R, hwf, hden, hfree, hm, hQ⟩
  unfold PoolState.freeLimbs at hfree
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hm_orig := hm
  unfold BiPool.At BiPool.LimbsAt at hm
  dsimp only [Func.wp, bi_neg, bi_neg_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have haOdd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hmin : a = 0x8000000000000001#64 := by assumption
        have hi : isInlineInt za := (BigInt.Denotes.inline_iff hden).mp haOdd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hzaMin : za = -4611686018427387904 := by
            have h1 : encodeInline za = encodeInline (-4611686018427387904) := by
              rw [encodeInline_min]; exact hmin
            exact encodeInline_inj hi (by unfold isInlineInt; omega) h1
          have hbl : biLimbs za = 1 := by
            rw [hzaMin]; unfold biLimbs
            exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)
          refine wp_call_spec hMag1 ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
            by unfold PoolState.freeLimbs; omega,
            by unfold BiPool.LimbsAt; framecalc using hm, ?_⟩
          dsimp only
          intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
          have hzEq : (if (0#64 : BitVec 64) = 0#64 then
              ((4611686018427387904 : BitVec 64).toNat : Int)
              else -((4611686018427387904 : BitVec 64).toNat : Int)) = -za := by
            rw [hzaMin, show (4611686018427387904 : BitVec 64).toNat = 4611686018427387904 from by
              decide]
            simp
          have hden'' : BigInt.Denotes st' res (-za) := by
            have : BigInt.Denotes st' res (if (0#64 : BitVec 64) = 0#64 then
                ((4611686018427387904 : BitVec 64).toNat : Int)
                else -((4611686018427387904 : BitVec 64).toNat : Int)) := hden'
            rwa [hzEq] at this
          dsimp only [wp]
          refine hQ res st' m' hwf' hExt (by omega) hne' hden'' ?_
          unfold BiPool.At; rw [hExt.2.1, hscr']; framecalc using hm'
        · exact absurd hi hni
    · ftactic =>
        have haOdd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hnotMin : a ≠ 0x8000000000000001#64 := by assumption
        have hi : isInlineInt za := (BigInt.Denotes.inline_iff hden).mp haOdd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hneMin : za ≠ -4611686018427387904 := fun h => by
            apply hnotMin; rw [h]; exact encodeInline_min
          have hniNeg : isInlineInt (-za) := by unfold isInlineInt at hi ⊢; omega
          have henc := encodeInline_neg hi hneMin
          change Q (2#64 - encodeInline za, ()) m
          rw [henc]
          exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st) (by omega)
            (encodeInline_ne_zero _) (Or.inl ⟨hniNeg, rfl⟩) hm_orig
        · exact absurd hi hni
    · ftactic =>
        have haEv : (a &&& 1#64) = 0#64 := by bv_omega
        have hni : ¬ isInlineInt za := fun hi => by
          have := BigInt.Denotes.and1_eq_one_of_inline hden hi
          rw [haEv] at this; exact absurd this (by decide)
        rcases hden with ⟨hi, _⟩ | ⟨_, hne, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
        · exact absurd hi hni
        · let idx := (a >>> (1 : Nat)).toNat - 1
          let n := biLimbs za
          have ⟨hidxBv, hidxTN⟩ := bv64_idx_of_handle2 (idx := idx) (by omega) hbv
          have hmul : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idx := by
            rw [bv64_mul8_div8 (by omega), hidxTN]
          have hbound : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
            rw [hmul]; omega
          have hmul1 : ((((a >>> (1 : Nat)) - 1#64) + 1#64) * 8#64).toNat / 8 = idx + 1 := by
            rw [bv64_add_mul8_div8 (by rw [hidxTN, show (1#64).toNat = 1 from rfl]; omega),
              hidxTN, show (1#64).toNat = 1 from rfl]
          have hbound1 : ((((a >>> (1 : Nat)) - 1#64) + 1#64) * 8#64).toNat / 8 <
              st.limbs.length := by rw [hmul1]; omega
          have hget : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound =
              BitVec.ofNat 64 (2 * n + if za < 0 then 1 else 0) := by
            rw [← list_getD_eq_getElem2 st.limbs hbound 0#64, hmul]; exact hhdr
          have ⟨hdecSgn, hdecLen⟩ := bv64_hdr_decode2
            (neg := if za < 0 then 1 else 0) hnm (by by_cases h : za < 0 <;> simp [h])
          have hnewNeg : ((st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound &&& 1#64)
              ^^^ 1#64) = if za < 0 then 0#64 else 1#64 := by
            rw [hget, hdecSgn]; by_cases h : za < 0 <;> simp only [h, ↓reduceIte] <;> decide
          have hlenIdx : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len :=
            bv64_mul8_toNat_div8 (by omega)
          have hboundLen : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 < st.limbs.length := by
            rw [hlenIdx]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ ¬ isInlineInt (-za)) ?_ ?_
              · rintro _ ⟨⟩ m1 ⟨hm1, hniNeg⟩
                subst m1
                dsimp only [Blocks.get_here]
                sym =>
                  fsteps
                  · ftactic =>
                      have hnbv : (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound
                          >>> (1 : Nat)).toNat = n := by
                        rw [hget, hdecLen, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                      have ha1 : a.toNat / 2 ^ 1 = idx + 1 := by
                        have := congrArg BitVec.toNat hbv
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                        rw [this]; omega
                      have hIdxEq : (2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8 = idx := by rw [ha1]; omega
                      have hnbv' : (st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega)).toNat / 2 ^ 1 = n := by
                        have hEq : st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                            (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) =
                            st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound := by
                          congr 1
                        rw [hEq, ← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight]
                        exact hnbv
                      have hhc : (2 ^ 64 - st.len % 2 ^ 64 + st.limbs.length) % 2 ^ 64 <
                          ((st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                            (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega)).toNat / 2 ^ 1 +
                            BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 := by assumption
                      rw [hnbv', show BitVec.toNat (1 : BitVec 64) = 1 from rfl] at hhc
                      unfold biMaxLimbs at hnm
                      omega
                  · ftactic =>
                      rename_i m1 pk0 hpk0 hpk0Len hm1
                      let newNegBv : BitVec 64 := if za < 0 then 0#64 else 1#64
                      have hnewNegOr : newNegBv = 0#64 ∨ newNegBv = 1#64 := by
                        by_cases h : za < 0 <;> simp [newNegBv, h]
                      let limbs0 := st.limbs.set st.len ((BitVec.ofNat 64 n <<< 1#64) ||| newNegBv)
                      have hpk0Eq : pk0 = limbs0 := by
                        have h1 :
                            (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                            (1 : Nat)) = BitVec.ofNat 64 n := by rw [hget, hdecLen]
                        have hpk0' : pk0 = st.limbs.set ((BitVec.ofNat 64 st.len * 8#64).toNat / 8)
                            ((st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                              (1 : Nat)) <<< 1#64 |||
                            ((st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound &&&
                              1#64) ^^^ 1#64)) := hpk0
                        rw [hlenIdx, h1, hnewNeg] at hpk0'
                        exact hpk0'
                      subst hpk0Eq
                      have hlimbs0Len : limbs0.length = st.limbs.length := by simp [limbs0]
                      have hsp1 := array64_split2 st.limbsPtr limbs0 (st.len + 1) (by omega)
                      have hspL := array64_split3 st.limbsPtr (limbs0.take (st.len + 1)) (idx + 1) n
                        (by simp [List.length_take, hlimbs0Len]; omega)
                      have hspR := array64_split2 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)))
                        (limbs0.drop (st.len + 1)) n (by simp [List.length_drop, hlimbs0Len]; omega)
                      let srcSlice := ((limbs0.take (st.len + 1)).drop (idx + 1)).take n
                      let dstSlice := (limbs0.drop (st.len + 1)).take n
                      have hsrcEq : srcSlice = (st.limbs.drop (idx + 1)).take n := by
                        apply List.ext_getElem
                        · simp [srcSlice, List.length_take, List.length_drop, hlimbs0Len]; omega
                        · intro i hi1 hi2
                          simp only [List.length_take, List.length_drop] at hi2
                          simp only [srcSlice, List.getElem_take, List.getElem_drop, limbs0]
                          exact List.getElem_set_ne (by omega : st.len ≠ idx + 1 + i) _
                      have hsrcLen : srcSlice.length = n := by
                        simp [srcSlice, List.length_take, List.length_drop, hlimbs0Len]; omega
                      have hdstLen : dstSlice.length = n := by
                        simp [dstSlice, List.length_take, List.length_drop, hlimbs0Len]; omega
                      have hptrDst : st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64 =
                          st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) :=
                        bv64_ptr_add_mul8_one2 st.limbsPtr (by omega)
                      have hptrSrc :
                          st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64 =
                          st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := by
                        rw [hidxBv]; exact bv64_ptr_add_mul8_one2 st.limbsPtr (by omega)
                      have hnbv :
                          (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                          (1 : Nat)).toNat = n := by
                        rw [hget, hdecLen, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                      refine wp_call_spec hCopy ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨dstSlice, srcSlice,
                        cell64 pool st.limbsPtr ⋆
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 st.limbsPtr ((limbs0.take (st.len + 1)).take (idx + 1)) ⋆
                        array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + n)))
                          ((limbs0.take (st.len + 1)).drop (idx + 1 + n)) ⋆
                        array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) +
                          BitVec.ofNat 64 (8 * n)) ((limbs0.drop (st.len + 1)).drop n) ⋆
                        array64 st.scratchPtr st.scratch ⋆ R,
                        by change
                            (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                            (1 : Nat)).toNat ≤ dstSlice.length; rw [hnbv]; omega,
                        by change
                            (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                            (1 : Nat)).toNat ≤ srcSlice.length; rw [hnbv]; omega,
                        ?_, ?_⟩
                      · change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
                          dstSlice ⋆
                          array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                            srcSlice ⋆ _) m1
                        rw [hptrDst, hptrSrc]
                        rw [hsp1, hspL, hspR] at hm1
                        framecalc using hm1
                      · intro m2 hm2
                        let limbs' :=
                          limbs0.take (st.len + 1) ++ srcSlice ++ limbs0.drop (st.len + 1 + n)
                        have hlimbs'Len : limbs'.length = st.limbs.length := by
                          simp [limbs', List.length_take, List.length_drop, hlimbs0Len, hsrcLen]
                          omega
                        have hdstUpd : srcSlice.take n ++ dstSlice.drop n = srcSlice := by
                          rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
                            List.append_nil]
                        have hm2Re : (cell64 pool st.limbsPtr ⋆
                            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                            cell64 (pool + 24#64) st.scratchPtr ⋆
                            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                            array64 st.limbsPtr limbs' ⋆
                            array64 st.scratchPtr st.scratch ⋆ R) m2 := by
                          have hnbv' : (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat /
                              8]'hbound >>> (1 : Nat)).toNat = n := hnbv
                          change (array64
                              (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
                            (srcSlice.take
                                (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                                  (1 : Nat)).toNat ++
                              dstSlice.drop
                                (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                                  (1 : Nat)).toNat) ⋆
                            array64
                              (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                              srcSlice ⋆ _) m2 at hm2
                          rw [hnbv', hptrDst, hptrSrc, hdstUpd] at hm2
                          have hptrDrop : st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) +
                              BitVec.ofNat 64 (8 * n) =
                              st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1 + n)) :=
                            bv64_ptr_add_off8_2 st.limbsPtr (by omega) (by omega)
                          rw [hptrDrop, List.drop_drop] at hm2
                          have hjn := array64_join3 st.limbsPtr (limbs0.take (st.len + 1))
                            srcSlice (limbs0.drop (st.len + 1 + n)) (st.len + 1) n
                            (by simp [List.length_take, hlimbs0Len]; omega) hsrcLen
                          rw [← hjn, hspL]
                          framecalc using hm2
                        clear hm2 hm1 hm
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i m3 hm3
                            let st' : PoolState :=
                              { st with len := st.len + 1 + n, limbs := limbs' }
                            have hlenBv : BitVec.ofNat 64 st.len + 1#64 +
                                (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                                  (1 : Nat)) = BitVec.ofNat 64 (st.len + 1 + n) := by
                              rw [hget, hdecLen]; exact bv64_add_one_add2 (by omega) (by omega)
                            have hwf' : st'.Wf :=
                              ⟨by dsimp [st']; omega, by dsimp [st']; omega, hwf3⟩
                            have hExt : st.Extends st' := by
                              refine ⟨rfl, rfl, hlimbs'Len, rfl, by dsimp [st']; omega, ?_⟩
                              dsimp only [st', limbs']
                              rw [List.append_assoc, List.take_append_of_le_length
                                (by simp [List.length_take, hlimbs0Len]; omega),
                                List.take_take, Nat.min_eq_left (by omega)]
                              exact pool_set_extends_take (by omega)
                            have ⟨hresEq, hresNe, hresEv, hresIdx⟩ :=
                              bv64_handle_of_idx2 (len := st.len) (by omega)
                            have hblNeg : biLimbs (-za) = n := biLimbs_neg za
                            have hzaNe0 : za ≠ 0 := fun h0 => by
                              rw [h0] at hni; exact hni isInlineInt_zero
                            have hden' : BigInt.Denotes st'
                                ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) (-za) := by
                              refine Or.inr ⟨hniNeg, hresNe, hresEv,
                                by dsimp [st']; rw [hresIdx, hblNeg]; omega,
                                by rw [hblNeg]; exact hn1, by rw [hblNeg]; exact hnm,
                                by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
                              · dsimp only [st']
                                rw [hresIdx, hblNeg, list_getD_eq_getElem2 limbs' (by omega) 0#64]
                                have h1 : limbs'[st.len]'(by omega) =
                                    (limbs0.take (st.len + 1))[st.len]'(by
                                      simp [List.length_take, hlimbs0Len]; omega) := by
                                  simp only [limbs', List.append_assoc]
                                  rw [List.getElem_append_left (by
                                    simp [List.length_take, hlimbs0Len]; omega)]
                                rw [h1, List.getElem_take]
                                simp only [limbs0, List.getElem_set_self]
                                have hsh := bv64_shl1_or_neg2 hnm hnewNegOr
                                rw [show (BitVec.ofNat 64 n <<< 1#64) =
                                  (BitVec.ofNat 64 n <<< (1 : Nat)) from rfl, hsh]
                                by_cases hneg : za < 0
                                · have hnot : ¬ -za < 0 := by omega
                                  simp only [newNegBv, hneg, hnot, ↓reduceIte]; rfl
                                · have hlt0 : -za < 0 := by omega
                                  simp only [newNegBv, hneg, hlt0, ↓reduceIte]; rfl
                              · dsimp only [st']
                                rw [hresIdx, hblNeg]
                                have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
                                  simp [List.length_take, hlimbs0Len]; omega
                                have hd := List.drop_left (l₁ := limbs0.take (st.len + 1))
                                  (l₂ := srcSlice ++ limbs0.drop (st.len + 1 + n))
                                rw [hl1] at hd
                                have ht := List.take_left (l₁ := srcSlice)
                                  (l₂ := limbs0.drop (st.len + 1 + n))
                                rw [hsrcLen] at ht
                                have hsl : (limbs'.drop (st.len + 1)).take n = srcSlice := by
                                  simp only [limbs', List.append_assoc]; rw [hd, ht]
                                rw [hsl, hsrcEq, hval, Int.natAbs_neg]
                              · dsimp only [st']
                                rw [hresIdx, hblNeg, list_getD_eq_getElem2 limbs' (by omega) 0#64]
                                have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
                                  simp [List.length_take, hlimbs0Len]; omega
                                have hget' : limbs'[st.len + n]'(by omega) =
                                    srcSlice[n - 1]'(by omega) := by
                                  simp only [limbs', List.append_assoc]
                                  rw [List.getElem_append_right (by omega),
                                    List.getElem_append_left (by omega)]
                                  congr 1; omega
                                rw [hget']
                                have hgetSrc : srcSlice[n - 1]'(by omega) =
                                    st.limbs[idx + n]'(by omega) := by
                                  simp only [srcSlice, List.getElem_take, List.getElem_drop, limbs0]
                                  rw [List.getElem_set_ne (by omega)]
                                  congr 1; omega
                                rw [hgetSrc, ← list_getD_eq_getElem2 st.limbs (by omega) 0#64]
                                exact htop
                            apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64) st' m3 hwf' hExt
                              (by dsimp [st']; omega) hresNe hden'
                            unfold BiPool.At BiPool.LimbsAt
                            dsimp only [st']
                            rw [hlimbs'Len, ← hlenBv]
                            framecalc using hm3
              · intro J hJ
                have ha1 : a.toNat / 2 ^ 1 = idx + 1 := by
                  have := congrArg BitVec.toNat hbv
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                  rw [this]; omega
                have hIdx0 : (2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8 = idx := by rw [ha1]; omega
                have hIdx1 : (2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1 + 1) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8 = idx + 1 := by rw [ha1]; omega
                have hEl0 : st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) =
                    st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound := by
                  congr 1
                have hEl1 : st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1 + 1) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) =
                    st.limbs[idx + 1]'(by omega) := by
                  congr 1
                sym =>
                  fsteps
                  · ftactic =>
                      have hnEq1 : (st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>> (1 : Nat)) = 1#64 := by
                        assumption
                      have hnn1 : ((st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&& 1#64) ^^^ 1#64) = 1#64 := by
                        assumption
                      have hlimbB : st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1 + 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) = 0x4000000000000000#64 := by
                        assumption
                      rw [hEl0, hget, hdecLen] at hnEq1
                      have hnVal : n = 1 := by
                        have := congrArg BitVec.toNat hnEq1
                        rw [BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega),
                          show (1#64).toNat = 1 from rfl] at this
                        exact this
                      rw [hEl0, hnewNeg] at hnn1
                      have hzaNn : ¬ za < 0 := fun h => by
                        simp only [h, ↓reduceIte] at hnn1; exact absurd hnn1 (by decide)
                      rw [hEl1] at hlimbB
                      have hzaEq : za = 4611686018427387904 := by
                        have hsl : (st.limbs.drop (idx + 1)).take 1 =
                            [st.limbs[idx + 1]'(by omega)] := by
                          rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
                            List.take_zero]
                        rw [show biLimbs za = 1 from hnVal, hsl, limbsVal_singleton, hlimbB] at hval
                        have htn : (0x4000000000000000#64).toNat = 4611686018427387904 := by decide
                        rw [htn] at hval; omega
                      have hnegEq : -za = -4611686018427387904 := by omega
                      have hminInl : isInlineInt (-za) := by unfold isInlineInt; omega
                      change Q (0x8000000000000001#64, ()) m
                      rw [← encodeInline_min, ← hnegEq]
                      exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st) (by omega)
                        (encodeInline_ne_zero _) (Or.inl ⟨hminInl, rfl⟩) hm_orig
                  · ftactic =>
                      have hne : st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1 + 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) ≠ 0x4000000000000000#64 := by
                        assumption
                      rw [hEl1] at hne
                      refine ⟨rfl, fun hnegI => ?_⟩
                      unfold isInlineInt at hni hnegI
                      have hzaEq : za = 4611686018427387904 := by omega
                      have hnVal : n = 1 := by
                        change biLimbs za = 1; rw [hzaEq]; unfold biLimbs
                        exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)
                      have hsl : (st.limbs.drop (idx + 1)).take 1 =
                          [st.limbs[idx + 1]'(by omega)] := by
                        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
                          List.take_zero]
                      rw [show biLimbs za = 1 from hnVal, hsl, limbsVal_singleton, hzaEq] at hval
                      have hlb : st.limbs[idx + 1]'(by omega) = 0x4000000000000000#64 := by
                        apply BitVec.eq_of_toNat_eq; rw [hval]; decide
                      exact hne hlb
                  · ftactic =>
                      have hne : ((st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&& 1#64) ^^^ 1#64) ≠ 1#64 := by
                        assumption
                      rw [hEl0, hnewNeg] at hne
                      refine ⟨rfl, fun hnegI => ?_⟩
                      unfold isInlineInt at hni hnegI
                      have hzaNn : ¬ za < 0 := by omega
                      simp only [hzaNn, ↓reduceIte] at hne; exact hne rfl
                  · ftactic =>
                      have hne : (st.limbs[(2 ^ 64 - 1 % 2 ^ 64 + a.toNat / 2 ^ 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>> (1 : Nat)) ≠ 1#64 := by
                        assumption
                      rw [hEl0, hget, hdecLen] at hne
                      refine ⟨rfl, fun hnegI => ?_⟩
                      unfold isInlineInt at hni hnegI
                      have hzaEq : za = 4611686018427387904 := by omega
                      have hnVal : biLimbs za = 1 := by
                        rw [hzaEq]; unfold biLimbs
                        exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)
                      rw [hnVal] at hne; exact hne rfl

end

end LeanQbe.T.Std.BigNum.Proofs
