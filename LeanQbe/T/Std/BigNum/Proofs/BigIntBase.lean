/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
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
# WP Soundness Proofs for Base `BigInt` Operations (`Proofs/BigIntBase.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for the 10 foundational
`BigInt` functions:
`bi_pool_init`, `bi_is_neg`, `bi_limb_len`, `bi_unpack_mag`, `bi_from_mag1`, `bi_pack_limbs`,
`bi_from_i64`, `bi_cmp_pool_mag`, `bi_cmp`, `bi_neg`.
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

/-! ## Private BitVec / Pool Helper Lemmas -/

private theorem bv64_hdr_decode {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1#64) = BitVec.ofNat 64 neg ∧
    (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  unfold biMaxLimbs at hn
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    have h1 : (2 * n + neg) &&& 1 = (2 * n + neg) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * n + neg) 1]
    rw [h1]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega

private theorem bv64_idx_of_handle {h : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 58)
    (hh : h = BitVec.ofNat 64 (2 * (idx + 1))) :
    ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
    ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
  have h1 : (h >>> (1 : Nat)).toNat = idx + 1 := by
    rw [hh, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
    rw [BitVec.toNat_sub, h1, show (1#64).toNat = 1 from rfl]; omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), h2⟩

private theorem bv64_handle_of_idx {len : Nat} (hlen : len < 2 ^ 58) :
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

private theorem bv64_shl1_or_neg {n : Nat} {neg : BitVec 64}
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
    have h1 : (2 * n ||| 1) = 2 * n + 1 := by
      have h2 := encodeInline_of_nonneg (n := n)
      -- Direct bitwise identity for `(2 * n) ||| 1`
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
    exact h1

private theorem list_getD_eq_getElem {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## 1. `bi_pool_init_wp` -/

public section

theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hHas _ m _ X hPre, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem bi_pool_init_wp (Γ : Env) :
    ∀ xs m Q X, biPoolInitSpec xs m Q X → Func.wp Γ bi_pool_init.body xs m Q X := by
  rintro ⟨pool, buf, totalW, scrW, ⟨⟩⟩ m Q X
    ⟨p0, p1, p2, p3, p4, ws, R, hlen, hlt58, hm, hErr, hOk⟩
  dsimp only [Func.wp, bi_pool_init, bi_pool_init_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : totalW.toNat < scrW.toNat := by bv_omega
        exact hErr hgt
    · ftactic =>
        rename_i hle_c m1 hm1
        have hle : scrW.toNat ≤ totalW.toNat := by bv_omega
        let limbsCap := totalW.toNat - scrW.toNat
        have hsub : (totalW - scrW).toNat = limbsCap := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
        have hsubBv : totalW - scrW = BitVec.ofNat 64 limbsCap := by
          apply BitVec.eq_of_toNat_eq
          rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hscrBv : scrW = BitVec.ofNat 64 scrW.toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hptr : buf + BitVec.ofNat 64 limbsCap * 8#64 =
            buf + BitVec.ofNat 64 (8 * limbsCap) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
        have htkLen : (ws.take limbsCap).length = limbsCap := List.length_take_of_le (by omega)
        have hdpLen : (ws.drop limbsCap).length = scrW.toNat := by
          rw [List.length_drop]; omega
        have hwf : PoolState.Wf
            { limbsPtr := buf, len := 0, limbs := ws.take limbsCap,
              scratchPtr := buf + BitVec.ofNat 64 (8 * limbsCap),
              scratch := ws.drop limbsCap } := by
          dsimp only [PoolState.Wf]
          rw [htkLen, hdpLen]
          exact ⟨Nat.zero_le _, by omega, by omega⟩
        apply hOk hle m1 hwf
        unfold BiPool.At BiPool.LimbsAt
        dsimp only
        rw [htkLen, hdpLen]
        rw [array64_split2 buf ws limbsCap (by omega)] at hm1
        rw [hsubBv, hptr] at hm1
        rw [← hscrBv]
        framecalc using hm1

/-! ## 2. `bi_is_neg_wp` -/

theorem bi_is_neg_wp (Γ : Env) :
    ∀ xs m Q X, biIsNegSpec xs m Q X → Func.wp Γ bi_is_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  unfold BiPool.At BiPool.LimbsAt at hm
  dsimp only [Func.wp, bi_is_neg, bi_is_neg_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi
          rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hsh]
          exact hQ
        · exact absurd hi hni
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by bv_omega
        have hni : ¬ isInlineInt z := fun hi => by
          have := BigInt.Denotes.and1_eq_one_of_inline hden hi
          rw [hev] at this; exact absurd this (by decide)
        rcases hden with ⟨hi, _⟩ | ⟨_, hne, _, hlen, hn1, hnm, hbv, hhdr, _, _⟩
        · exact absurd hi hni
        · let idx := (a >>> (1 : Nat)).toNat - 1
          have hwf1 := hwf.1
          have hwf2 := hwf.2.1
          have ⟨hidxBv, hidxToNat⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
          have hmul : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idx := by
            rw [bv64_mul8_div8 (by omega), hidxToNat]
          have hbound : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
            rw [hmul]; omega
          have hget : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound =
              BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
            rw [← list_getD_eq_getElem st.limbs hbound 0#64, hmul]; exact hhdr
          have hdec := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hnm
            (by by_cases h : z < 0 <;> simp [h])).1
          have hres : (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound &&&
              1#64) = if z < 0 then 1#64 else 0#64 := by
            rw [hget, hdec]; split <;> rfl
          sym =>
            fsteps
            ftactic =>
              change Q (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound &&& 1#64,
                ()) m
              rw [hres]; exact hQ

/-! ## 3. `bi_limb_len_wp` -/

theorem bi_limb_len_wp (Γ : Env) :
    ∀ xs m Q X, biLimbLenSpec xs m Q X → Func.wp Γ bi_limb_len.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  unfold BiPool.At BiPool.LimbsAt at hm
  dsimp only [Func.wp, bi_limb_len, bi_limb_len_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hz : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz
        simpa [biLimbs_zero] using hQ
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz
          contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        simpa [hbl] using hQ
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by bv_omega
        have hni : ¬ isInlineInt z := fun hi => by
          have := BigInt.Denotes.and1_eq_one_of_inline hden hi
          rw [hev] at this; exact absurd this (by decide)
        rcases hden with ⟨hi, _⟩ | ⟨_, hne, _, hlen, hn1, hnm, hbv, hhdr, _, _⟩
        · exact absurd hi hni
        · let idx := (a >>> (1 : Nat)).toNat - 1
          have hwf1 := hwf.1
          have hwf2 := hwf.2.1
          have ⟨hidxBv, hidxToNat⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
          have hmul : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idx := by
            rw [bv64_mul8_div8 (by omega), hidxToNat]
          have hbound : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
            rw [hmul]; omega
          have hget : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound =
              BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
            rw [← list_getD_eq_getElem st.limbs hbound 0#64, hmul]; exact hhdr
          have hdec := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hnm
            (by by_cases h : z < 0 <;> simp [h])).2
          sym =>
            fsteps
            ftactic =>
              change Q (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                (1 : Nat), ()) m
              rw [hget, hdec]; exact hQ

/-! ## 4. `bi_unpack_mag_wp` -/

theorem bi_unpack_mag_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biUnpackMagSpec xs m Q X → Func.wp Γ bi_unpack_mag.body xs m Q X := by
  rintro ⟨pool, a, dst, ⟨⟩⟩ m Q X ⟨st, z, dstXs, R, hwf, hden, hdstLen, hm, hQ⟩
  dsimp only [Func.wp, bi_unpack_mag, bi_unpack_mag_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hz : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz
        have hret := hQ dstXs m rfl (by simp [biLimbs_zero]) (by simp [biLimbs_zero]) hm
        simpa [biLimbs_zero] using hret
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz
          contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        have hdst0 : 0 < dstXs.length := by omega
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi
          have hmag := encodeInline_mag hi
          dsimp only at hmag
          have hsh1 : encodeInline z >>> 63#64 ≠ 0#64 := by assumption
          have hneg : z < 0 := by
            by_cases hlt : z < 0
            · exact hlt
            · rw [hsh] at hsh1; simp only [hlt, ↓reduceIte] at hsh1; exact absurd rfl hsh1
          sym =>
            fsteps
            ftactic =>
              rename_i m1 pk hpk_eq hpk_len hm1
              have hmagEq : (0#64 - (encodeInline z >>> (1 : Nat) |||
                  encodeInline z &&& 0x8000000000000000#64)) = BitVec.ofNat 64 z.natAbs := by
                simpa [hneg, biSignBit] using hmag
              have hpk_set : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs) := by
                simpa [hmagEq] using hpk_eq
              have htake : limbsVal (pk.take 1) = z.natAbs := by
                rw [hpk_set]
                rcases dstXs with _ | ⟨x0, rest⟩
                · simp at hdst0
                · simp only [List.set_cons_zero, List.take_succ_cons, List.take_zero,
                    limbsVal_singleton, BitVec.toNat_ofNat]
                  unfold isInlineInt at hi; omega
              have hnz : pk[0]! ≠ 0#64 := by
                rw [hpk_set]
                rcases dstXs with _ | ⟨x0, rest⟩
                · simp at hdst0
                · simp only [List.set_cons_zero, List.getElem!_cons_zero]
                  intro h0
                  have := congrArg BitVec.toNat h0
                  rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at this
                  unfold isInlineInt at hi; omega
              have hret := hQ pk m1 hpk_len (by rw [hbl]; exact htake)
                (fun _ => by rw [hbl]; exact hnz) (by framecalc using hm1)
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh]; simp only [hneg, ↓reduceIte]; decide
              change Q (2#64 ||| encodeInline z >>> 63#64, ()) m1
              rw [hres]; exact hret
        · exact absurd hi hni
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by bv_omega
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz
          contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        have hdst0 : 0 < dstXs.length := by omega
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi
          have hmag := encodeInline_mag hi
          dsimp only at hmag
          have hsh0 : encodeInline z >>> 63#64 = 0#64 := by assumption
          have hnn : ¬ z < 0 := fun hlt => by
            rw [hsh] at hsh0; simp only [hlt, ↓reduceIte] at hsh0; exact absurd hsh0 (by decide)
          sym =>
            fsteps
            ftactic =>
              rename_i m1 pk hpk_eq hpk_len hm1
              have hmagEq : (encodeInline z >>> (1 : Nat) |||
                  encodeInline z &&& 0x8000000000000000#64) = BitVec.ofNat 64 z.natAbs := by
                simpa [hnn, biSignBit] using hmag
              have hpk_set : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs) := by
                simpa [hmagEq] using hpk_eq
              have htake : limbsVal (pk.take 1) = z.natAbs := by
                rw [hpk_set]
                rcases dstXs with _ | ⟨x0, rest⟩
                · simp at hdst0
                · simp only [List.set_cons_zero, List.take_succ_cons, List.take_zero,
                    limbsVal_singleton, BitVec.toNat_ofNat]
                  unfold isInlineInt at hi; omega
              have hnz : pk[0]! ≠ 0#64 := by
                rw [hpk_set]
                rcases dstXs with _ | ⟨x0, rest⟩
                · simp at hdst0
                · simp only [List.set_cons_zero, List.getElem!_cons_zero]
                  intro h0
                  have := congrArg BitVec.toNat h0
                  rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at this
                  unfold isInlineInt at hi; omega
              have hret := hQ pk m1 hpk_len (by rw [hbl]; exact htake)
                (fun _ => by rw [hbl]; exact hnz) (by framecalc using hm1)
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh0]; simp only [hnn, ↓reduceIte]; decide
              change Q (2#64 ||| encodeInline z >>> 63#64, ()) m1
              rw [hres]; exact hret
        · exact absurd hi hni
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by bv_omega
        have hni : ¬ isInlineInt z := fun hi => by
          have := BigInt.Denotes.and1_eq_one_of_inline hden hi
          rw [hev] at this; exact absurd this (by decide)
        rcases hden with ⟨hi, _⟩ | ⟨_, hne, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
        · exact absurd hi hni
        · let idx := (a >>> (1 : Nat)).toNat - 1
          let n := biLimbs z
          have hwf1 := hwf.1
          have hwf2 := hwf.2.1
          have ⟨hidxBv, hidxToNat⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
          have hmul : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 = idx := by
            rw [bv64_mul8_div8 (by omega), hidxToNat]
          have hbound : (((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8 < st.limbs.length := by
            rw [hmul]; omega
          have hget : st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound =
              BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) := by
            rw [← list_getD_eq_getElem st.limbs hbound 0#64, hmul]; exact hhdr
          have hdecN := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hnm
            (by by_cases h : z < 0 <;> simp [h])).2
          have hsp := array64_split3 st.limbsPtr st.limbs (idx + 1) n (by omega)
          let srcSlice := (st.limbs.drop (idx + 1)).take n
          have hsrcLen : srcSlice.length = n := by
            simp [srcSlice, List.length_take, List.length_drop]; omega
          have hptrSrc : st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64 =
              st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_mul, hidxToNat, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : idx * 8 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : idx * 8 + 8 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * (idx + 1) < 2 ^ 64)]
            omega
          sym =>
            fsteps
            ftactic =>
              refine wp_call_spec hCopy ?_
              refine ⟨dstXs, srcSlice,
                cell64 pool st.limbsPtr ⋆
                array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
                array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + n)))
                  (st.limbs.drop (idx + 1 + n)) ⋆ R,
                ?_, ?_, ?_, ?_⟩
              · change (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                  (1 : Nat)).toNat ≤ dstXs.length
                rw [hget, hdecN, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                omega
              · change (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                  (1 : Nat)).toNat ≤ srcSlice.length
                rw [hget, hdecN, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                omega
              · dsimp only [vals, Arg.val]
                change (array64 dst dstXs ⋆
                  array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                    srcSlice ⋆ _) m
                rw [hptrSrc]
                rw [hsp] at hm
                framecalc using hm
              · intro m' hm'
                dsimp only [vals, Arg.val] at hm'
                have hnbv : (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                    (1 : Nat)).toNat = n := by
                  rw [hget, hdecN, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                let dstXs' := srcSlice.take n ++ dstXs.drop n
                have hdl' : dstXs'.length = dstXs.length := by
                  simp [dstXs', hsrcLen]; omega
                have htk_eq : dstXs'.take n = srcSlice := by
                  have h1 : srcSlice.take n = srcSlice := List.take_of_length_le (by omega)
                  rw [show dstXs' = srcSlice ++ dstXs.drop n from by simp [dstXs', h1]]
                  have := List.take_left (l₁ := srcSlice) (l₂ := dstXs.drop n)
                  rwa [hsrcLen] at this
                have hval' : limbsVal (dstXs'.take n) = z.natAbs := by rw [htk_eq]; exact hval
                have htop' : 0 < n → dstXs'[n - 1]! ≠ 0#64 := fun _ => by
                  have hlt1 : n - 1 < (dstXs'.take n).length := by rw [htk_eq, hsrcLen]; omega
                  have h1 : dstXs'[n - 1]! = (dstXs'.take n)[n - 1]! := by
                    rw [getElem!_pos dstXs' (n - 1) (by omega),
                      getElem!_pos (dstXs'.take n) (n - 1) hlt1, List.getElem_take]
                  rw [h1, htk_eq, getElem!_pos srcSlice (n - 1) (by omega)]
                  simp only [srcSlice, List.getElem_take, List.getElem_drop]
                  have heqEl : st.limbs[idx + 1 + (n - 1)]'(by omega) =
                      st.limbs[idx + n]'(by omega) := by congr 1; omega
                  rw [heqEl, ← list_getD_eq_getElem st.limbs (by omega) 0#64]
                  exact htop
                have hm_rest : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
                    array64 dst dstXs' ⋆ R) m' := by
                  rw [hsp]
                  change (array64 dst
                    (srcSlice.take
                        (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                          (1 : Nat)).toNat ++
                      dstXs.drop
                        (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound >>>
                          (1 : Nat)).toNat) ⋆
                    array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                      srcSlice ⋆ _) m' at hm'
                  rw [hptrSrc, hnbv] at hm'
                  framecalc using hm'
                dsimp only [wp]
                change Q (st.limbs[(((a >>> (1 : Nat)) - 1#64) * 8#64).toNat / 8]'hbound, ()) m'
                rw [hget]
                exact hQ dstXs' m' hdl' hval' htop' hm_rest

/-! ## 5. `bi_from_mag1_wp` -/

private theorem bi_from_mag1_alloc_step {pool neg mag : BitVec 64} {st : PoolState}
    {pk0 pk1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64) (hfree : 2 ≤ st.limbs.length - st.len)
    (hmag_ne : mag ≠ 0#64)
    (hni : ¬ isInlineInt (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)))
    (hpk0 : pk0 = st.limbs.set ((BitVec.ofNat 64 st.len * 8#64).toNat / 8) (2#64 ||| neg))
    (hpk1 : pk1 = pk0.set (((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8) mag)
    (hm1 : (cell64 pool st.limbsPtr ⋆
        (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len + 2#64) ⋆
          (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            (cell64 (pool + 24#64) st.scratchPtr ⋆
              (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                (array64 st.limbsPtr pk1 ⋆ R)))))) m1)
    (hQ : let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ R) m' → Q (res, ()) m') :
    Q ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64, ()) m1 := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hlenIdx : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len :=
    bv64_mul8_toNat_div8 (by omega)
  have hlen1Idx : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 = st.len + 1 := by
    rw [bv64_add_mul8_div8 (by rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  let limbs' := (st.limbs.set st.len (2#64 ||| neg)).set (st.len + 1) mag
  have hpk1_eq : pk1 = limbs' := by rw [hpk1, hpk0, hlenIdx, hlen1Idx]
  subst hpk1_eq
  have hpos : 0 < mag.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hmag_ne (BitVec.eq_of_toNat_eq h0))
  let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
  have hnatAbs : z.natAbs = mag.toNat := by
    rcases hneg with rfl | rfl <;> simp [z]
  have hbl : biLimbs z = 1 := by
    unfold biLimbs; rw [hnatAbs]
    exact limbLenNat_eq_one_of_pos_lt hpos mag.isLt
  have hlen2Bv : BitVec.ofNat 64 st.len + 2#64 = BitVec.ofNat 64 (st.len + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let st' : PoolState := { st with len := st.len + 2, limbs := limbs' }
  have hlen' : limbs'.length = st.limbs.length := by simp [limbs']
  have hwf' : st'.Wf := ⟨by dsimp [st']; omega, by dsimp [st']; omega, hwf3⟩
  have hExt : st.Extends st' := by
    refine ⟨rfl, rfl, hlen', rfl, by dsimp [st']; omega, ?_⟩
    dsimp only [st', limbs']
    rw [pool_set_extends_take (by omega), pool_set_extends_take (by omega)]
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have hden' : BigInt.Denotes st' ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
    refine Or.inr ⟨hni, hresNe, hresEv, by dsimp [st']; rw [hresIdx, hbl]; omega,
      by omega, by rw [hbl]; decide, by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
    · dsimp only [st']
      rw [hresIdx, hbl, list_getD_eq_getElem limbs' (by omega) 0#64]
      simp only [limbs', List.getElem_set_ne (by omega : st.len + 1 ≠ st.len),
        List.getElem_set_self]
      rcases hneg with rfl | rfl
      · have hnot : ¬ (mag.toNat : Int) < 0 := by omega
        simp only [z, ↓reduceIte, hnot]; decide
      · have hlt0 : -(mag.toNat : Int) < 0 := by omega
        simp only [z, show (1#64 = 0#64) = False from by decide, ↓reduceIte, hlt0]; decide
    · dsimp only [st']
      rw [hresIdx, hbl]
      have hsl : (limbs'.drop (st.len + 1)).take 1 = [mag] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
        simp [limbs']
      rw [hsl, limbsVal_singleton, hnatAbs]
    · dsimp only [st']
      rw [hresIdx, hbl, list_getD_eq_getElem limbs' (by omega) 0#64]
      simp [limbs', hmag_ne]
  apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64) st' m1 hwf' hExt (by dsimp [st']; omega)
    rfl hresNe hden'
  unfold BiPool.LimbsAt
  dsimp only [st']
  rw [hlen', ← hlen2Bv]
  framecalc using hm1

theorem bi_from_mag1_wp (Γ : Env) :
    ∀ xs m Q X, biFromMag1Spec xs m Q X → Func.wp Γ bi_from_mag1.body xs m Q X := by
  rintro ⟨pool, neg, mag, ⟨⟩⟩ m Q X ⟨st, R, hwf, hneg, hfree, hm, hQ⟩
  unfold PoolState.freeLimbs at hfree
  unfold BiPool.LimbsAt at hm
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hlenIdx : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len :=
    bv64_mul8_toNat_div8 (by omega)
  have hlen1Idx : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 = st.len + 1 := by
    rw [bv64_add_mul8_div8 (by rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbound0 : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 < st.limbs.length := by
    rw [hlenIdx]; omega
  have hbound1 : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 < st.limbs.length := by
    rw [hlen1Idx]; omega
  dsimp only [Func.wp, bi_from_mag1, bi_from_mag1_body]
  sym =>
    fsteps
    · ftactic =>
        have hmag0 : mag = 0#64 := by assumption
        subst hmag0
        have hz0 : (if neg = 0#64 then ((0#64).toNat : Int) else -((0#64).toNat : Int)) = 0 := by
          split <;> simp
        rw [hz0] at hQ
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) rfl (by decide)
          (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
    · ftactic =>
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg0 : neg = 0#64 := by assumption
        have hlt : mag.toNat < 2 ^ 62 := by bv_omega
        have hz : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
            (mag.toNat : Int) := by simp [hneg0]
        rw [hz] at hQ
        have hi : isInlineInt (mag.toNat : Int) := by unfold isInlineInt; omega
        have henc : (mag <<< 1#64) ||| 1#64 = encodeInline (mag.toNat : Int) := by
          rw [encodeInline_of_nonneg hlt, show BitVec.ofNat 64 mag.toNat = mag from by simp]
        change Q ((mag <<< 1#64) ||| 1#64, ()) m
        rw [henc]
        exact hQ (encodeInline (mag.toNat : Int)) st m hwf (PoolState.Extends.refl st) (by omega)
          rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg0 : neg = 0#64 := by assumption
        have hge : 2 ^ 62 ≤ mag.toNat := by bv_omega
        have hni : ¬ isInlineInt
            (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) := by
          simp only [hneg0, ↓reduceIte, isInlineInt]; omega
        exact bi_from_mag1_alloc_step hwf hneg hfree hmag_ne hni hpk0 hpk1 hm2 hQ
    · ftactic =>
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg1 : neg = 1#64 := by
          have : neg ≠ 0#64 := by assumption
          rcases hneg with rfl | rfl
          · exact absurd rfl this
          · rfl
        have hle : mag.toNat ≤ 2 ^ 62 := by bv_omega
        have hpos : 0 < mag.toNat :=
          Nat.pos_of_ne_zero (fun h0 => hmag_ne (BitVec.eq_of_toNat_eq h0))
        have hz : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
            -(mag.toNat : Int) := by simp [hneg1]
        rw [hz] at hQ
        have hi : isInlineInt (-(mag.toNat : Int)) := by unfold isInlineInt; omega
        have henc : ((0#64 - mag) <<< 1#64) ||| 1#64 = encodeInline (-(mag.toNat : Int)) := by
          rw [encodeInline_of_neg hpos hle, show BitVec.ofNat 64 mag.toNat = mag from by simp]
        change Q (((0#64 - mag) <<< 1#64) ||| 1#64, ()) m
        rw [henc]
        exact hQ (encodeInline (-(mag.toNat : Int))) st m hwf (PoolState.Extends.refl st) (by omega)
          rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg1 : neg = 1#64 := by
          have : neg ≠ 0#64 := by assumption
          rcases hneg with rfl | rfl
          · exact absurd rfl this
          · rfl
        have hgt : 2 ^ 62 < mag.toNat := by bv_omega
        have hni : ¬ isInlineInt
            (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) := by
          simp only [hneg1, show (1#64 = 0#64) = False from by decide, ↓reduceIte, isInlineInt]
          omega
        exact bi_from_mag1_alloc_step hwf hneg hfree hmag_ne hni hpk0 hpk1 hm2 hQ

/-! ## 6. `bi_pack_limbs_wp` -/

private theorem limbLenNat_eq_of_bounds {v k : Nat}
    (hlo : 2 ^ (64 * k) ≤ v) (hhi : v < 2 ^ (64 * (k + 1))) :
    limbLenNat v = k + 1 := by
  have hpos : 0 < v := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hne : v ≠ 0 := by omega
  unfold limbLenNat
  simp only [hne, ↓reduceIte]
  have h1 : 64 * k ≤ v.log2 := (Nat.le_log2 hne).mpr hlo
  have h2 : v.log2 < 64 * (k + 1) := (Nat.log2_lt hne).mpr hhi
  omega

private theorem trimLenLoop_eq_limbLenNat (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) := by
  have hle : trimLenLoop xs n ≤ xs.length := Nat.le_trans (trimLenLoop_le xs n) hn
  have hval : limbsVal (xs.take (trimLenLoop xs n)) = limbsVal (xs.take n) :=
    limbsVal_trimLenLoop xs n hn
  cases htn : trimLenLoop xs n with
  | zero =>
    have h0 : limbsVal (xs.take n) = 0 := (trimLenLoop_eq_zero_iff xs n hn).mp htn
    rw [h0]; rfl
  | succ k =>
    have hpos : 0 < trimLenLoop xs n := by omega
    have hlast := getLast_take_ne_zero xs n hpos hn
    rw [htn] at hlast hle hval
    have hlen : (xs.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
    have hne : xs.take (k + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hlb : 2 ^ (64 * k) ≤ limbsVal (xs.take (k + 1)) := by
      rw [list_getLast!_eq_getLast _ hne] at hlast
      simpa [hlen] using limbsVal_ge_pow_of_nonzero_last hne hlast
    have hub : limbsVal (xs.take (k + 1)) < 2 ^ (64 * (k + 1)) := limbsVal_take_lt_pow xs (k + 1)
    rw [← hval]
    exact (limbLenNat_eq_of_bounds (k := k) hlb hub).symm

theorem bi_pack_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biPackLimbsSpec xs m Q X → Func.wp Γ bi_pack_limbs.body xs m Q X := by
  rintro ⟨pool, neg, src, n, ⟨⟩⟩ m Q X ⟨st, srcXs, R, hwf, hneg, hnLe, hmax0, hfree0, hm, hQ0⟩
  unfold PoolState.freeLimbs at hfree0
  let v := limbsVal (srcXs.take n.toNat)
  let z : Int := if neg = 0#64 then (v : Int) else -(v : Int)
  have hmax : biLimbs z < biMaxLimbs := hmax0
  have hfree : biLimbs z + 1 ≤ st.limbs.length - st.len := hfree0
  have hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
      st'.scratch = st.scratch →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
      Q (res, ()) m' := hQ0
  clear hmax0 hfree0 hQ0
  have hnatAbs : z.natAbs = v := by rcases hneg with rfl | rfl <;> simp [z]
  have htnEq : trimLenLoop srcXs n.toNat = biLimbs z := by
    unfold biLimbs; rw [hnatAbs]; exact trimLenLoop_eq_limbLenNat srcXs n.toNat hnLe
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have htnLt64 : biLimbs z < 2 ^ 64 := by unfold biMaxLimbs at hmax; omega
  have htnToNat : (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  dsimp only [Func.wp, bi_pack_limbs, bi_pack_limbs_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_spec hTrim ?_
      dsimp only [vals, Arg.val]
      refine ⟨srcXs, BiPool.LimbsAt pool st ⋆ R, hnLe, by framecalc using hm, ?_⟩
      rw [htnEq]
      have hsrc0 : 0 < biLimbs z → 0 < srcXs.length := by
        intro hpos
        have := trimLenLoop_le srcXs n.toNat
        omega
      sym =>
        fsteps
        · ftactic =>
            have hbz0 : BitVec.ofNat 64 (biLimbs z) = 0#64 := by assumption
            have h0 : biLimbs z = 0 := by
              have := congrArg BitVec.toNat hbz0; rwa [htnToNat] at this
            have hv0 : v = 0 := by
              have := (trimLenLoop_eq_zero_iff srcXs n.toNat hnLe).mp (by rw [htnEq, h0])
              exact this
            have hz0 : z = 0 := by rcases hneg with rfl | rfl <;> simp [z, hv0]
            rw [hz0] at hQ
            exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) rfl (by decide)
              (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
        · ftactic =>
            have hbz1 : BitVec.ofNat 64 (biLimbs z) = 1#64 := by assumption
            have h1 : biLimbs z = 1 := by
              have := congrArg BitVec.toNat hbz1; rwa [htnToNat] at this
            have hsrcPos : 0 < srcXs.length := hsrc0 (by omega)
            have hvEq : v = (srcXs[0]'hsrcPos).toNat := by
              have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe
              rw [htnEq, h1] at htv
              rcases srcXs with _ | ⟨x0, rest⟩
              · simp at hsrcPos
              · simp only [List.take_succ_cons, List.take_zero, limbsVal_singleton] at htv
                exact htv.symm
            sym =>
              fsteps
              ftactic =>
                refine wp_call_spec hMag1 ?_
                dsimp only [vals, Arg.val]
                refine ⟨st, array64 src srcXs ⋆ R, hwf, hneg, by unfold PoolState.freeLimbs; omega,
                  by framecalc using hm, ?_⟩
                dsimp only
                intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
                have hget0 : srcXs[0 / 8]'(by omega) = srcXs[0]'hsrcPos := rfl
                rw [hget0, ← hvEq] at hden'
                dsimp only [wp]
                exact hQ res st' m' hwf' hExt (by omega) hscr' hne' hden' (by framecalc using hm')
        · ftactic =>
            have hne0 : BitVec.ofNat 64 (biLimbs z) ≠ 0#64 := by assumption
            have hne1 : BitVec.ofNat 64 (biLimbs z) ≠ 1#64 := by assumption
            have hge2 : 2 ≤ biLimbs z := by
              have h0 : biLimbs z ≠ 0 := fun h => hne0 (by simp [h])
              have h1 : biLimbs z ≠ 1 := fun h => hne1 (by simp [h])
              omega
            have hlenIdx : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len :=
              bv64_mul8_toNat_div8 (by omega)
            have hbound0 : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 < st.limbs.length := by
              rw [hlenIdx]; omega
            unfold BiPool.LimbsAt at hm
            sym =>
              fsteps
              · ftactic =>
                  unfold biMaxLimbs at hmax
                  have hlt : (BitVec.ofNat 64 (biLimbs z)).toNat < 268435455 := by
                    rw [htnToNat]; omega
                  exfalso; bv_omega
              · ftactic =>
                  rename_i m1 pk0 hpk0 hpk0Len hm1
                  let tn := biLimbs z
                  have htnLeSrc : tn ≤ srcXs.length := by
                    have := trimLenLoop_le srcXs n.toNat; omega
                  let limbs0 := st.limbs.set st.len ((BitVec.ofNat 64 tn <<< 1#64) ||| neg)
                  have hpk0Eq : pk0 = limbs0 := by
                    simpa [hlenIdx, tn, limbs0] using hpk0
                  subst hpk0Eq
                  have hlimbs0Len : limbs0.length = st.limbs.length := by simp [limbs0]
                  have hsp := array64_split3 st.limbsPtr limbs0 (st.len + 1) tn (by omega)
                  let dstSlice := (limbs0.drop (st.len + 1)).take tn
                  have hdstLen : dstSlice.length = tn := by
                    simp [dstSlice, List.length_take, List.length_drop, hlimbs0Len]; omega
                  have hptrDst : st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64 =
                      st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) := by
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                    rw [Nat.mod_eq_of_lt (by omega : st.len < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : st.len * 8 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : st.len * 8 + 8 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 8 * (st.len + 1) < 2 ^ 64)]
                    omega
                  refine wp_call_spec hCopy ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨dstSlice, srcXs,
                    cell64 pool st.limbsPtr ⋆
                    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                    cell64 (pool + 24#64) st.scratchPtr ⋆
                    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                    array64 st.limbsPtr (limbs0.take (st.len + 1)) ⋆
                    array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1 + tn)))
                      (limbs0.drop (st.len + 1 + tn)) ⋆ R,
                    by change (BitVec.ofNat 64 tn).toNat ≤ dstSlice.length; rw [htnToNat]; omega,
                    by change (BitVec.ofNat 64 tn).toNat ≤ srcXs.length; rw [htnToNat]; omega,
                    ?_, ?_⟩
                  · change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
                      dstSlice ⋆ array64 src srcXs ⋆ _) m1
                    rw [hptrDst]; rw [hsp] at hm1; framecalc using hm1
                  · intro m2 hm2
                    let limbs' :=
                      limbs0.take (st.len + 1) ++ srcXs.take tn ++ limbs0.drop (st.len + 1 + tn)
                    have hlimbs'Len : limbs'.length = st.limbs.length := by
                      simp [limbs', List.length_take, List.length_drop, hlimbs0Len]; omega
                    have hdstUpd : srcXs.take (BitVec.ofNat 64 tn).toNat ++
                        dstSlice.drop (BitVec.ofNat 64 tn).toNat = srcXs.take tn := by
                      rw [htnToNat, List.drop_eq_nil_of_le (by omega), List.append_nil]
                    have hm2Re : (cell64 pool st.limbsPtr ⋆
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 st.limbsPtr limbs' ⋆ array64 src srcXs ⋆ R) m2 := by
                      change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
                        (srcXs.take (BitVec.ofNat 64 tn).toNat ++
                          dstSlice.drop (BitVec.ofNat 64 tn).toNat) ⋆
                        array64 src srcXs ⋆ _) m2 at hm2
                      rw [hptrDst, hdstUpd] at hm2
                      have hjn := array64_join3 st.limbsPtr (limbs0.take (st.len + 1))
                        (srcXs.take tn) (limbs0.drop (st.len + 1 + tn)) (st.len + 1) tn
                        (by simp [List.length_take, hlimbs0Len]; omega)
                        (by simp [List.length_take]; omega)
                      rw [← hjn]
                      framecalc using hm2
                    clear hm2
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i m3 hm3
                        let st' : PoolState := { st with len := st.len + 1 + tn, limbs := limbs' }
                        have hlenBv : BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn =
                            BitVec.ofNat 64 (st.len + 1 + tn) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                          rw [Nat.mod_eq_of_lt (by omega : st.len < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : st.len + 1 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : tn < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : st.len + 1 + tn < 2 ^ 64)]
                        have hwf' : st'.Wf := ⟨by dsimp [st']; omega, by dsimp [st']; omega, hwf3⟩
                        have hExt : st.Extends st' := by
                          refine ⟨rfl, rfl, hlimbs'Len, rfl, by dsimp [st']; omega, ?_⟩
                          dsimp only [st', limbs']
                          rw [List.append_assoc, List.take_append_of_le_length
                            (by simp [List.length_take, hlimbs0Len]; omega),
                            List.take_take, Nat.min_eq_left (by omega)]
                          exact pool_set_extends_take (by omega)
                        have ⟨hresEq, hresNe, hresEv, hresIdx⟩ :=
                          bv64_handle_of_idx (len := st.len) (by omega)
                        have hvGe : 2 ^ 64 ≤ v := by
                          have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe
                          have hlast := getLast_take_ne_zero srcXs n.toNat (by omega) hnLe
                          rw [htnEq] at htv hlast
                          have hneNil : srcXs.take tn ≠ [] := by
                            intro h
                            have hl := List.length_take_of_le htnLeSrc
                            rw [h] at hl; simp at hl; omega
                          rw [list_getLast!_eq_getLast _ hneNil] at hlast
                          have hlb := limbsVal_ge_pow_of_nonzero_last hneNil hlast
                          rw [List.length_take_of_le htnLeSrc, htv] at hlb
                          have hp : 2 ^ 64 ≤ 2 ^ (64 * (tn - 1)) :=
                            Nat.pow_le_pow_right (by decide) (by omega)
                          exact Nat.le_trans hp hlb
                        have hni : ¬ isInlineInt z := by
                          unfold isInlineInt
                          rcases hneg with rfl | rfl <;> simp only [z, ↓reduceIte] <;> omega
                        have hden' : BigInt.Denotes st'
                            ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
                          refine Or.inr ⟨hni, hresNe, hresEv, by dsimp [st']; rw [hresIdx]; omega,
                            by omega, hmax, by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
                          · dsimp only [st']
                            rw [hresIdx, list_getD_eq_getElem limbs' (by omega) 0#64]
                            have h1 : limbs'[st.len]'(by omega) =
                                (limbs0.take (st.len + 1))[st.len]'(by
                                  simp [List.length_take, hlimbs0Len]; omega) := by
                              simp only [limbs', List.append_assoc]
                              rw [List.getElem_append_left (by
                                simp [List.length_take, hlimbs0Len]; omega)]
                            rw [h1, List.getElem_take]
                            simp only [limbs0, List.getElem_set_self]
                            have hsh := bv64_shl1_or_neg hmax hneg
                            rw [show (BitVec.ofNat 64 tn <<< 1#64) =
                              (BitVec.ofNat 64 tn <<< (1 : Nat)) from rfl, hsh]
                            rcases hneg with rfl | rfl
                            · have hnot : ¬ (v : Int) < 0 := by omega
                              simp only [z, ↓reduceIte, hnot]; rfl
                            · have hlt0 : -(v : Int) < 0 := by omega
                              simp only [z, show (1#64 = 0#64) = False from by decide, ↓reduceIte,
                                hlt0]; rfl
                          · dsimp only [st']
                            rw [hresIdx]
                            have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
                              simp [List.length_take, hlimbs0Len]; omega
                            have hl2 : (srcXs.take tn).length = tn :=
                              List.length_take_of_le htnLeSrc
                            have hd := List.drop_left (l₁ := limbs0.take (st.len + 1))
                              (l₂ := srcXs.take tn ++ limbs0.drop (st.len + 1 + tn))
                            rw [hl1] at hd
                            have ht := List.take_left (l₁ := srcXs.take tn)
                              (l₂ := limbs0.drop (st.len + 1 + tn))
                            rw [hl2] at ht
                            have hsl : (limbs'.drop (st.len + 1)).take tn = srcXs.take tn := by
                              simp only [limbs', List.append_assoc]; rw [hd, ht]
                            rw [hsl]
                            have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe
                            rw [htnEq] at htv
                            exact htv.trans hnatAbs.symm
                          · dsimp only [st']
                            rw [hresIdx, list_getD_eq_getElem limbs' (by omega) 0#64]
                            have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
                              simp [List.length_take, hlimbs0Len]; omega
                            have hl2 : (srcXs.take tn).length = tn :=
                              List.length_take_of_le htnLeSrc
                            have hget : limbs'[st.len + tn]'(by omega) =
                                srcXs[tn - 1]'(by omega) := by
                              simp only [limbs', List.append_assoc]
                              rw [List.getElem_append_right (by omega),
                                List.getElem_append_left (by omega), List.getElem_take]
                              congr 1; omega
                            rw [hget]
                            have hnz := trimLenLoop_nonzero srcXs n.toNat (by omega)
                            rw [htnEq, getElem!_pos srcXs (tn - 1) (by omega)] at hnz
                            exact hnz
                        apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64) st' m3 hwf' hExt
                          (by dsimp [st']; omega) rfl hresNe hden'
                        unfold BiPool.LimbsAt
                        dsimp only [st']
                        rw [hlimbs'Len, ← hlenBv]
                        framecalc using hm3

/-! ## 7. `bi_from_i64_wp` -/

theorem bi_from_i64_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec) :
    ∀ xs m Q X, biFromI64Spec xs m Q X → Func.wp Γ bi_from_i64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  unfold Func.wp bi_from_i64 bi_from_i64_body
  wp_unfold
  constructor
  · intro hlt
    have h1 : (x + 0x4000000000000000#64).toNat < (0x8000000000000000#64).toNat :=
      of_decide_eq_true hlt
    have hi : isInlineInt x.toInt := (bv64_inline_check x).mp h1
    have henc := bv64_ofNat_lt_2_62_encode hi
    change Q ((x <<< 1#64) ||| 1#64, ()) m
    rw [henc]
    exact hQ (encodeInline x.toInt) st m hwf (PoolState.Extends.refl st) (by omega)
      (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm
  · intro _
    refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧
        mv.1.toNat = x.toInt.natAbs) ?_ ?_
    · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨rfl, hmv⟩
      dsimp only [Blocks.get_here]
      have ⟨hshr, _⟩ := bv64_sign_mag x
      have hneg : x >>> 63#64 = 0#64 ∨ x >>> 63#64 = 1#64 := by
        rw [hshr]; split <;> simp
      refine wp_call_spec hMag1 ?_
      dsimp only [vals, Arg.val]
      unfold BiPool.At at hm
      refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, hneg, hfree,
        by framecalc using hm, ?_⟩
      dsimp only
      intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
      have hzEq : (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) =
          x.toInt := by
        rw [hshr, hmv]
        by_cases h : x.toInt < 0
        · simp only [h, ↓reduceIte, show (1#64 = 0#64) = False from by decide]; omega
        · simp only [h, ↓reduceIte]; omega
      have hden'' : BigInt.Denotes st' res x.toInt := by
        have : BigInt.Denotes st' res
            (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) := hden'
        rwa [hzEq] at this
      dsimp only [wp]
      refine hQ res st' m' hwf' hExt hlen' hne' hden'' ?_
      unfold BiPool.At; rw [hExt.2.1, hscr']; framecalc using hm'
    · intro J hJ
      wp_unfold
      have ⟨hshr, hmag⟩ := bv64_sign_mag x
      constructor
      · intro hne
        have hneg : x.toInt < 0 := by
          by_cases h : x.toInt < 0
          · exact h
          · rw [show x >>> 63 = x >>> 63#64 from rfl, hshr] at hne
            simp only [h, ↓reduceIte] at hne; exact absurd rfl hne
        exact hJ _ _ ⟨rfl, by
          change (0#64 - x).toNat = _
          simpa only [hneg, ↓reduceIte] using hmag⟩
      · intro h0
        have hnn : ¬ x.toInt < 0 := fun h => by
          rw [show x >>> 63 = x >>> 63#64 from rfl, hshr] at h0
          simp only [h, ↓reduceIte] at h0; exact absurd h0 (by decide)
        exact hJ _ _ ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

end

end LeanQbe.T.Std.BigNum.Proofs
