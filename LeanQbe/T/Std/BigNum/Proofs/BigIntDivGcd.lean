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
# WP Soundness Proofs for `BigInt` DivMod & GCD (`Proofs/BigIntDivGcd.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_divmod`, `bi_gcd`.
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

/-! ## Private Pointer, Slice, Arithmetic & Scratch-Join Helpers -/

private theorem bv64_ptr_mul8 (p : BitVec 64) {k : Nat} (hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8 = p + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ptr_add_mul8 (p : BitVec 64) (k1 k2 : Nat)
    (h1 : k1 < 2 ^ 58) (h2 : k2 < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k1) + BitVec.ofNat 64 k2 * 8 =
      p + BitVec.ofNat 64 (8 * (k1 + k2)) := by
  rw [bv64_ptr_mul8 _ h2, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_ptr_add8 (p : BitVec 64) (k : Nat) (hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + 8 = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_hdr_decode {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1) = BitVec.ofNat 64 neg ∧
    (BitVec.ofNat 64 (2 * n + neg) >>> 1) = BitVec.ofNat 64 n := by
  unfold biMaxLimbs at hn
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : (2 * n + neg) &&& 1 = (2 * n + neg) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * n + neg) 1]
    rw [h1]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega

private theorem bv64_inline_both {st : PoolState} {a b : BitVec 64} {za zb : Int}
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hodd : ((a &&& b) &&& 1#64) ≠ 0#64) :
    isInlineInt za ∧ isInlineInt zb := by
  have ha1 : (a &&& 1#64) ≠ 0#64 := by
    intro h; apply hodd
    rw [BitVec.and_assoc, BitVec.and_comm b 1#64, ← BitVec.and_assoc, h, BitVec.zero_and]
  have hb1 : (b &&& 1#64) ≠ 0#64 := by
    intro h; apply hodd
    rw [BitVec.and_assoc, h, BitVec.and_zero]
  exact ⟨(BigInt.Denotes.inline_iff hda).mp ha1, (BigInt.Denotes.inline_iff hdb).mp hb1⟩

private theorem bv64_inline_mag {z : Int} (hi : isInlineInt z) :
    let a := encodeInline z
    let ua := (a >>> 1#64) ||| (a &&& biSignBit)
    a >>> 63#64 = (if z < 0 then 1#64 else 0#64) ∧
    (if z < 0 then 0#64 - ua else ua).toNat = z.natAbs := by
  dsimp only
  have hsh := encodeInline_shr63 hi
  have hmag := encodeInline_mag hi
  dsimp only at hmag
  refine ⟨hsh, ?_⟩
  rw [hmag, BitVec.toNat_ofNat]
  unfold isInlineInt at hi
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem bi_qneg_bit (za zb : Int) :
    let qn := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (qn = 0#64 ∨ qn = 1#64) ∧
    ∀ m : Nat, (if qn = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)) := by
  dsimp only
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · have hx : (1#64 ^^^ 1#64) = 0#64 := by decide
    rw [hx]; exact ⟨Or.inl rfl, fun m => by simp⟩
  · have hx : (1#64 ^^^ 0#64) = 1#64 := by decide
    rw [hx]; exact ⟨Or.inr rfl, fun m => by simp [show (1#64 = 0#64) = False from by decide]⟩
  · have hx : (0#64 ^^^ 1#64) = 1#64 := by decide
    rw [hx]; exact ⟨Or.inr rfl, fun m => by simp [show (1#64 = 0#64) = False from by decide]⟩
  · have hx : (0#64 ^^^ 0#64) = 0#64 := by decide
    rw [hx]; exact ⟨Or.inl rfl, fun m => by simp⟩

private theorem biLimbs_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < biLimbs z := by
  unfold biLimbs limbLenNat
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  simp only [hne, ↓reduceIte]; omega

private theorem array64_split5 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 : Nat)
    (hk : k1 + k2 + k3 + k4 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         (xs.drop (k1 + k2 + k3 + k4))) := by
  rw [array64_split4 a xs k1 k2 k3 (by omega)]
  have hk4 : k4 ≤ (xs.drop (k1 + k2 + k3)).length := by simp; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)))
    (xs.drop (k1 + k2 + k3)) k4 hk4,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2 + k3) + 8 * k4 = 8 * (k1 + k2 + k3 + k4) by omega]
  simp only [← sep_assoc]

private theorem array64_join5 (a : BitVec 64) (s1 s2 s3 s4 s5 : List (BitVec 64))
    (k1 k2 k3 k4 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) (h4 : s4.length = k4) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5) := by
  have h1234 := array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3
  have hlen : (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 := by
    simp only [List.length_append, h1, h2, h3, h4]
  rw [array64_append, hlen, ← h1234]

private theorem array64_split7 (a : BitVec 64) (xs : List (BitVec 64))
    (k1 k2 k3 k4 k5 k6 : Nat) (hk : k1 + k2 + k3 + k4 + k5 + k6 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         ((xs.drop (k1 + k2 + k3 + k4)).take k5) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
         ((xs.drop (k1 + k2 + k3 + k4 + k5)).take k6) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5 + k6)))
         (xs.drop (k1 + k2 + k3 + k4 + k5 + k6))) := by
  rw [array64_split6 a xs k1 k2 k3 k4 k5 (by omega)]
  have hk6 : k6 ≤ (xs.drop (k1 + k2 + k3 + k4 + k5)).length := by simp; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
    (xs.drop (k1 + k2 + k3 + k4 + k5)) k6 hk6,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2 + k3 + k4 + k5) + 8 * k6 = 8 * (k1 + k2 + k3 + k4 + k5 + k6) by omega]
  simp only [← sep_assoc]

private theorem array64_join7 (a : BitVec 64) (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64))
    (k1 k2 k3 k4 k5 k6 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3)
    (h4 : s4.length = k4) (h5 : s5.length = k5) (h6 : s6.length = k6) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5))) s6 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5 + k6))) s7) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have h123456 := array64_join6 a s1 s2 s3 s4 s5 s6 k1 k2 k3 k4 k5 h1 h2 h3 h4 h5
  have hlen : (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = k1 + k2 + k3 + k4 + k5 + k6 := by
    simp only [List.length_append, h1, h2, h3, h4, h5, h6]
  rw [array64_append, hlen, ← h123456]

private theorem nat_gcd_step (u v : Nat) : Nat.gcd v (u % v) = Nat.gcd u v := by
  rw [Nat.gcd_comm v (u % v), ← Nat.gcd_rec v u, Nat.gcd_comm]

private theorem limbsVal_pos_of_nonzero_last {xs : List (BitVec 64)} {n : Nat}
    (hnPos : 0 < n) (hnLe : n ≤ xs.length) (hnz : xs[n - 1]! ≠ 0#64) :
    0 < limbsVal (xs.take n) := by
  have htkLen : (xs.take n).length = n := List.length_take_of_le hnLe
  have hneNil : xs.take n ≠ [] := by intro h; rw [h] at htkLen; simp at htkLen; omega
  have hlast : (xs.take n).getLast hneNil ≠ 0#64 := by
    rw [List.getLast_eq_getElem, List.getElem_take]
    simpa [htkLen, getElem!_pos xs (n - 1) (by omega)] using hnz
  have hlb := limbsVal_ge_pow_of_nonzero_last hneNil hlast
  have hpow : 0 < 2 ^ (64 * ((xs.take n).length - 1)) := Nat.two_pow_pos _
  omega

/-- Shared tail helper for `bi_divmod`: packs `qBuf` & optional `rBuf`, stores `*rem_out`,
and rejoins the 7-slice scratch buffer. -/
private theorem wp_divmod_pack_ret {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem qNeg qPtr rPtr : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {s1 s2 s3 s4 s5 s6 s7 qXs rXs : List (BitVec 64)}
    {R Rq Rr : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hqNeg : qNeg = 0#64 ∨ qNeg = 1#64)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hs1 : s1.length = biLimbs za) (hs2 : s2.length = biLimbs zb)
    (hs3 : s3.length = biLimbs za) (hs4 : s4.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hqLenLe : qLen ≤ qXs.length) (hqLenLt : qLen < 2 ^ 64)
    (hrLenLe : rLen ≤ rXs.length) (hrLenLt : rLen < 2 ^ 64)
    (hqVal : (if qNeg = 0#64 then (limbsVal (qXs.take qLen) : Int)
        else -(limbsVal (qXs.take qLen) : Int)) = za.ediv zb)
    (hrVal : (limbsVal (rXs.take rLen) : Int) = za.emod zb)
    (hSplitQ : ∀ m', (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
        array64 st.scratchPtr s1 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) s2 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + biLimbs zb))) s4 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + 2 * biLimbs zb))) s5 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (3 * biLimbs za + 2 * biLimbs zb + 1))) s6 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (3 * biLimbs za + 3 * biLimbs zb + 1))) s7 ⋆ R) m' →
        (BiPool.LimbsAt pool st ⋆ array64 qPtr qXs ⋆ optCell64 remOut oldRem ⋆ Rq) m')
    (hRejoinQ : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ optCell64 remOut w ⋆
         array64 st.scratchPtr s1 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) s2 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + biLimbs zb))) s4 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + 2 * biLimbs zb))) s5 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64
           (8 * (3 * biLimbs za + 2 * biLimbs zb + 1))) s6 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64
           (8 * (3 * biLimbs za + 3 * biLimbs zb + 1))) s7 ⋆ R) m')
    (hSplitR : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m')
    (hRejoinR : ∀ st2 m' w,
        (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m' →
        (BiPool.LimbsAt pool st2 ⋆ optCell64 remOut w ⋆
         array64 st.scratchPtr s1 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) s2 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + biLimbs zb))) s4 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + 2 * biLimbs zb))) s5 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64
           (8 * (3 * biLimbs za + 2 * biLimbs zb + 1))) s6 ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64
           (8 * (3 * biLimbs za + 3 * biLimbs zb + 1))) s7 ⋆ R) m')
    (hm : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
        array64 st.scratchPtr s1 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) s2 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + biLimbs zb))) s4 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * biLimbs za + 2 * biLimbs zb))) s5 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (3 * biLimbs za + 2 * biLimbs zb + 1))) s6 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (3 * biLimbs za + 3 * biLimbs zb + 1))) s7 ⋆ R) m)
    (hQ : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
      (Arg.var pool, Arg.var qNeg, Arg.var qPtr, Arg.var (BitVec.ofNat 64 qLen), PUnit.unit)
      fun pq =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
        (Arg.var pq.fst, Arg.imm 0, PUnit.unit)) fun p0 =>
      Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var pq.fst, PUnit.unit)) Blocks.nil)
          fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
          (Arg.var remOut, Arg.imm 0, PUnit.unit)) fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
            (Arg.var pool, Arg.imm 0, Arg.var rPtr, Arg.var (BitVec.ofNat 64 rLen), PUnit.unit)
            fun pr =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
            (Arg.var pr.fst, Arg.imm 0, PUnit.unit)) fun p2 =>
          Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
            (Expr.store (Arg.var pr.fst) (Arg.var remOut)
              (Expr.jump Js.fst (Arg.var pr.fst, PUnit.unit))))
          (Expr.jump Js.fst (Arg.imm 1, PUnit.unit)))) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf3 := hwf.2.2
  have hqLim : biLimbs (za.ediv zb) ≤ na := biLimbs_ediv_le za zb hbNe0
  have hrLim : biLimbs (za.emod zb) ≤ nb := biLimbs_emod_le za zb hbNe0
  have hqMax : biLimbs (za.ediv zb) < biMaxLimbs := by
    unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs; omega
  have hrMax : biLimbs (za.emod zb) < biMaxLimbs := by
    unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs; omega
  have hqToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLenLt]
  have hrToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLenLt]
  have hfree' : na + nb + 2 ≤ st.limbs.length - st.len := hfree
  let scr' := s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7
  have hscr'Len : scr'.length = st.scratch.length := by
    simp only [scr', List.length_append, hs1, hs2, hs3, hs4, hs5, hs6]; omega
  have hjn' : (array64 st.scratchPtr s1 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7) =
      array64 st.scratchPtr scr' := by
    have hjn := array64_join7 st.scratchPtr s1 s2 s3 s4 s5 s6 s7 na nb na nb (na + 1) nb
      hs1 hs2 hs3 hs4 hs5 hs6
    rw [show na + nb + na = 2 * na + nb by omega,
      show 2 * na + nb + nb = 2 * na + 2 * nb by omega,
      show 2 * na + 2 * nb + (na + 1) = 3 * na + 2 * nb + 1 by omega,
      show 3 * na + 2 * nb + 1 + nb = 3 * na + 3 * nb + 1 by omega] at hjn
    exact hjn
  have hmQ := hSplitQ m hm
  refine wp_call_spec hPack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qXs, optCell64 remOut oldRem ⋆ Rq, hwf, hqNeg, by rw [hqToNat]; exact hqLenLe,
    by rw [hqToNat, hqVal]; exact hqMax,
    by rw [hqToNat, hqVal]; unfold PoolState.freeLimbs; omega,
    by framecalc using hmQ, ?_⟩
  dsimp only
  intro qh st1 m1 hwf1 hExt1 hlen1 hscr1 hqNe hqDen hm1
  rw [hqToNat, hqVal] at hlen1 hqDen
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ m' => Q (qh, ()) m') (fun _ _ _ h => h) ?_
      intro J hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hremNe : remOut ≠ 0#64 := hc
            have h00 : ((0 : BitVec 64) = 0#64) = True := by decide
            have hm1R := hSplitR st1 m1 oldRem (by framecalc using hm1)
            refine wp_call_spec hPack ?_
            dsimp only [vals, Arg.val]
            refine ⟨st1, rXs, optCell64 remOut oldRem ⋆ Rr, hwf1, Or.inl rfl,
              by rw [hrToNat]; exact hrLenLe,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]; exact hrMax,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]
                 unfold PoolState.freeLimbs; have := hExt1.2.2.1; have := hwf.1; omega,
              by framecalc using hm1R, ?_⟩
            dsimp only
            intro rh st2 m2 hwf2 hExt2 hlen2 hscr2 hrNe hrDen hm2
            simp only [hrToNat, hrVal, h00, ↓reduceIte] at hlen2 hrDen
            unfold optCell64 at hm2
            simp only [hremNe, ↓reduceIte] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m3 hm3
                have hm3Opt : (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆
                    optCell64 remOut rh ⋆ Rr) m3 := by
                  unfold optCell64; simp only [hremNe, ↓reduceIte]; framecalc using hm3
                have hm3Full := hRejoinR st2 m3 rh hm3Opt
                let st'' : PoolState := { st2 with scratch := scr' }
                have hExt12 : st.Extends st2 := PoolState.Extends.trans hExt1 hExt2
                have hwf'' : st''.Wf := ⟨hwf2.1, hwf2.2.1, by dsimp [st'']; omega⟩
                have hExt'' : st.Extends st'' :=
                  ⟨hExt12.1, hExt12.2.1, hExt12.2.2.1, by dsimp [st'']; exact hscr'Len,
                   hExt12.2.2.2.2.1, hExt12.2.2.2.2.2⟩
                have hExt2'' : st2.Extends st'' :=
                  ⟨rfl, rfl, rfl, by dsimp [st'']; rw [hscr'Len, hscr2, hscr1], Nat.le_refl _, rfl⟩
                have hqDen'' : BigInt.Denotes st'' qh (za.ediv zb) :=
                  BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt2'') hqDen
                have hrDen'' : BigInt.Denotes st'' rh (za.emod zb) :=
                  BigInt.Denotes.mono hExt2'' hrDen
                apply hQ qh rh st'' m3 hwf'' hExt''
                  (by dsimp [st'']; simp only [hremNe, ↓reduceIte]
                      change _ ≤ st.len + (na + nb + 2); omega) hqNe hqDen''
                  (fun _ => ⟨hrNe, hrDen''⟩) ?_
                unfold BiPool.LimbsAt at hm3Full
                unfold BiPool.At BiPool.LimbsAt
                dsimp only [st'']
                rw [hExt12.2.1, hExt12.2.2.2.1] at hm3Full
                rw [hExt12.2.1, hscr'Len, ← hjn']; framecalc using hm3Full
        · ftactic =>
            have hrem0 : remOut = 0#64 := hc
            have hm1Full := hRejoinQ st1 m1 oldRem (by framecalc using hm1)
            let st'' : PoolState := { st1 with scratch := scr' }
            have hwf'' : st''.Wf := ⟨hwf1.1, hwf1.2.1, by dsimp [st'']; omega⟩
            have hExt'' : st.Extends st'' :=
              ⟨hExt1.1, hExt1.2.1, hExt1.2.2.1, by dsimp [st'']; exact hscr'Len,
               hExt1.2.2.2.2.1, hExt1.2.2.2.2.2⟩
            have hExt1'' : st1.Extends st'' :=
              ⟨rfl, rfl, rfl, by dsimp [st'']; rw [hscr'Len, hscr1], Nat.le_refl _, rfl⟩
            have hqDen'' : BigInt.Denotes st'' qh (za.ediv zb) :=
              BigInt.Denotes.mono hExt1'' hqDen
            apply hQ qh oldRem st'' m1 hwf'' hExt''
              (by dsimp [st'']; simp only [hrem0, ↓reduceIte]
                  change _ ≤ st.len + (na + 1); omega) hqNe hqDen''
              (fun h => absurd hrem0 h) ?_
            unfold BiPool.LimbsAt at hm1Full
            unfold BiPool.At BiPool.LimbsAt
            dsimp only [st'']
            rw [hExt1.2.1, hExt1.2.2.2.1] at hm1Full
            rw [hExt1.2.1, hscr'Len, ← hjn']; framecalc using hm1Full

/-- Residual expression for the general multi-limb path of `bi_divmod`. -/
private abbrev biDivModGeneralExpr (pool a b remOut : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
    (Arg.var pool, Arg.var a, PUnit.unit) fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var b, PUnit.unit) fun p_1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
      (Arg.var p.fst, Arg.imm 268435455, PUnit.unit)) fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
        (Arg.var p_1.fst, Arg.imm 268435455, PUnit.unit)) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
        (Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
          (Arg.imm 3, Arg.var p.fst, PUnit.unit)) fun p_4 =>
        Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
          (Arg.imm 3, Arg.var p_1.fst, PUnit.unit)) fun p_5 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var p_4.fst, Arg.var p_5.fst, PUnit.unit)) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var p_6.fst, Arg.imm 1, PUnit.unit)) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var pool, Arg.imm 32, PUnit.unit)) fun p_8 =>
        Expr.load (Ty.bits 64) (Arg.var p_8.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var p_7.fst, Arg.var ld, PUnit.unit)) fun p_9 =>
        Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
          (Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var pool, Arg.imm 24, PUnit.unit)) fun p_10 =>
          Expr.load (Ty.bits 64) (Arg.var p_10.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_11 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var ld, Arg.var p_11.fst, PUnit.unit)) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p_1.fst, Arg.imm 8, PUnit.unit)) fun p_13 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_12.fst, Arg.var p_13.fst, PUnit.unit)) fun p_14 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_15 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_14.fst, Arg.var p_15.fst, PUnit.unit)) fun p_16 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p_1.fst, Arg.imm 8, PUnit.unit)) fun p_17 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_16.fst, Arg.var p_17.fst, PUnit.unit)) fun p_18 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_19 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_18.fst, Arg.var p_19.fst, PUnit.unit)) fun p_20 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.imm 1, Arg.imm 8, PUnit.unit)) fun p_21a =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_20.fst, Arg.var p_21a.fst, PUnit.unit)) fun p_21 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var a, Arg.var ld, PUnit.unit) fun p_22 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
            (Arg.var pool, Arg.var b, Arg.var p_12.fst, PUnit.unit) fun p_23 =>
          Expr.let_ (Op.mk (OpCode.and (Ty.bits 64))
            (Arg.var p_22.fst, Arg.imm 1, PUnit.unit)) fun p_24 =>
          Expr.let_ (Op.mk (OpCode.and (Ty.bits 64))
            (Arg.var p_23.fst, Arg.imm 1, PUnit.unit)) fun p_25 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bi_bn_divmod"
            (Arg.var ld, Arg.var p.fst, Arg.var p_12.fst, Arg.var p_1.fst,
             Arg.var p_14.fst, Arg.var p_16.fst, PUnit.unit) fun _ =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (Arg.var p_14.fst, Arg.var p.fst, PUnit.unit) fun p_26 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (Arg.var p_16.fst, Arg.var p_1.fst, PUnit.unit) fun p_27 =>
          Expr.let_ (Op.mk (OpCode.xor (Ty.bits 64))
            (Arg.var p_24.fst, Arg.var p_25.fst, PUnit.unit)) fun p_28 =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
              (Arg.var pool, Arg.var p_28.fst, Arg.var p_14.fst, Arg.var p_26.fst,
               PUnit.unit) fun pq =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
              (Arg.var pq.fst, Arg.imm 0, PUnit.unit)) fun p0 =>
            Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
              (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons
                (fun _ => Expr.ret (Arg.var pq.fst, PUnit.unit)) Blocks.nil) fun Js =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
                (Arg.var remOut, Arg.imm 0, PUnit.unit)) fun p1 =>
              Expr.jnz (Arg.var p1.fst)
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                  (Arg.var pool, Arg.imm 0, Arg.var p_16.fst, Arg.var p_27.fst,
                   PUnit.unit) fun pr =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
                  (Arg.var pr.fst, Arg.imm 0, PUnit.unit)) fun p2 =>
                Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                  (Expr.store (Arg.var pr.fst) (Arg.var remOut)
                    (Expr.jump Js.fst (Arg.var pr.fst, PUnit.unit))))
                (Expr.jump Js.fst (Arg.imm 1, PUnit.unit)))) Blocks.nil) fun JsOuter =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
            (Arg.var p_24.fst, Arg.imm 0, PUnit.unit)) fun p_29 =>
          Expr.jnz (Arg.var p_29.fst)
            (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
              (Arg.var p_27.fst, Arg.imm 0, PUnit.unit)) fun p_30 =>
            Expr.jnz (Arg.var p_30.fst)
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                (Arg.var p_14.fst, Arg.var p_26.fst, Arg.var p_18.fst, PUnit.unit) fun p_31 =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                (Arg.var p_12.fst, Arg.var p_1.fst, Arg.var p_16.fst, Arg.var p_27.fst,
                 Arg.var p_21.fst, PUnit.unit) fun p_32 =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                (Arg.var pool, Arg.var p_28.fst, Arg.var p_18.fst, Arg.var p_31.fst,
                 PUnit.unit) fun pq =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
                (Arg.var pq.fst, Arg.imm 0, PUnit.unit)) fun p0 =>
              Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons
                  (fun _ => Expr.ret (Arg.var pq.fst, PUnit.unit)) Blocks.nil) fun Js =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
                  (Arg.var remOut, Arg.imm 0, PUnit.unit)) fun p1 =>
                Expr.jnz (Arg.var p1.fst)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                    (Arg.var pool, Arg.imm 0, Arg.var p_21.fst, Arg.var p_32.fst,
                     PUnit.unit) fun pr =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
                    (Arg.var pr.fst, Arg.imm 0, PUnit.unit)) fun p2 =>
                  Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                    (Expr.store (Arg.var pr.fst) (Arg.var remOut)
                      (Expr.jump Js.fst (Arg.var pr.fst, PUnit.unit))))
                  (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))))
              (Expr.jump JsOuter.fst PUnit.unit))
            (Expr.jump JsOuter.fst PUnit.unit))))

/-- Private helper for the general multi-limb path of `bi_divmod`. -/
private theorem bi_divmod_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bi_bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b remOut oldRem : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hscr : 3 * biLimbs za + 3 * biLimbs zb + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (biDivModGeneralExpr pool a b remOut) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
  have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, za, optCell64 remOut oldRem ⋆ R, hwf, hda, by framecalc using hm, ?_⟩
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, zb, optCell64 remOut oldRem ⋆ R, hwf, hdb, by framecalc using hm, ?_⟩
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  sym =>
    fsteps_nogrp
    · ftactic => exfalso; unfold biOpLimbLimit at hnaLim; bv_omega
    · ftactic => exfalso; unfold biOpLimbLimit at hnbLim; bv_omega
    · ftactic =>
        unfold BiPool.At BiPool.LimbsAt at hm
        sym =>
          fsteps_nogrp
          ftactic =>
              let s1 := st.scratch.take na
              let s2 := (st.scratch.drop na).take nb
              let s3 := (st.scratch.drop (na + nb)).take na
              let s4 := (st.scratch.drop (2 * na + nb)).take nb
              let s5 := (st.scratch.drop (2 * na + 2 * nb)).take (na + 1)
              let s6 := (st.scratch.drop (3 * na + 2 * nb + 1)).take nb
              let s7 := st.scratch.drop (3 * na + 3 * nb + 1)
              have hs1 : s1.length = na := List.length_take_of_le (by omega)
              have hs2 : s2.length = nb := by simp [s2, List.length_take, List.length_drop]; omega
              have hs3 : s3.length = na := by simp [s3, List.length_take, List.length_drop]; omega
              have hs4 : s4.length = nb := by simp [s4, List.length_take, List.length_drop]; omega
              have hs5 : s5.length = na + 1 := by
                simp [s5, List.length_take, List.length_drop]; omega
              have hs6 : s6.length = nb := by simp [s6, List.length_take, List.length_drop]; omega
              have hs7 : 3 * na + 3 * nb + 1 + s7.length = st.scratch.length := by
                simp [s7, List.length_drop]; omega
              have hsp7 : array64 st.scratchPtr st.scratch =
                  (array64 st.scratchPtr s1 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7) := by
                have h := array64_split7 st.scratchPtr st.scratch na nb na nb (na + 1) nb (by omega)
                rw [show na + nb + na = 2 * na + nb by omega,
                  show 2 * na + nb + nb = 2 * na + 2 * nb by omega,
                  show 2 * na + 2 * nb + (na + 1) = 3 * na + 2 * nb + 1 by omega,
                  show 3 * na + 2 * nb + 1 + nb = 3 * na + 3 * nb + 1 by omega] at h
                exact h
              have hlimA : na < 2 ^ 58 := by unfold biOpLimbLimit at hnaLim; omega
              have hlimB : nb < 2 ^ 58 := by unfold biOpLimbLimit at hnbLim; omega
              have hpB : st.scratchPtr + BitVec.ofNat 64 na * 8 =
                  st.scratchPtr + BitVec.ofNat 64 (8 * na) := bv64_ptr_mul8 st.scratchPtr hlimA
              have hpQ : st.scratchPtr + BitVec.ofNat 64 (8 * na) + BitVec.ofNat 64 nb * 8 =
                  st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
                bv64_ptr_add_mul8 st.scratchPtr na nb hlimA hlimB
              have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 na * 8 =
                  st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) := by
                rw [bv64_ptr_add_mul8 st.scratchPtr (na + nb) na (by omega) hlimA]
                congr 2; omega
              have hpTq : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) +
                  BitVec.ofNat 64 nb * 8 =
                  st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) := by
                rw [bv64_ptr_add_mul8 st.scratchPtr (2 * na + nb) nb (by omega) hlimB]
                congr 2; omega
              have hpTr : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) +
                  BitVec.ofNat 64 na * 8 + 1 * 8 =
                  st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1)) := by
                rw [show (1 : BitVec 64) * 8 = (8 : BitVec 64) from by decide,
                  bv64_ptr_add_mul8 st.scratchPtr (2 * na + 2 * nb) na (by omega) hlimA,
                  bv64_ptr_add8 st.scratchPtr (2 * na + 2 * nb + na) (by omega)]
                congr 2; omega
              refine wp_call_spec hUnpack ?_
              dsimp only [vals, Arg.val]
              refine ⟨st, za, s1,
                cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                cell64 (pool + 24#64) st.scratchPtr ⋆
                cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                optCell64 remOut oldRem ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                hwf, hda, by omega, by rw [hsp7] at hm; framecalc using hm, ?_⟩
              intro aBuf m2 haLen haVal _ hm2
              refine wp_call_spec hUnpack ?_
              dsimp only [vals, Arg.val]
              refine ⟨st, zb, s2,
                cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                cell64 (pool + 24#64) st.scratchPtr ⋆
                cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                optCell64 remOut oldRem ⋆
                array64 st.scratchPtr aBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                hwf, hdb, by omega, by rw [hpB]; framecalc using hm2, ?_⟩
              intro bBuf m3 hbLen hbVal hbTop hm3
              dsimp only; clear hm hm2; rw [hpB] at hm3
              refine wp_call_spec hDiv ?_
              dsimp only [vals, Arg.val]
              refine ⟨aBuf, bBuf, s3, s4,
                BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                by rw [hnaToNat]; exact hnaPos, by rw [hnbToNat]; exact hnbPos,
                by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
                by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
                by rw [hnbToNat]; exact hbTop hnbPos,
                by rw [hpB, hpQ, hpR]; unfold BiPool.LimbsAt; framecalc using hm3, ?_⟩
              dsimp only
              intro qBuf rBuf m4 hqBufLen hrBufLen hqBufVal hrBufVal hm4
              clear hm3; rw [hpB, hpQ, hpR] at hm4
              rw [hnaToNat, hnbToNat, haVal, hbVal] at hqBufVal hrBufVal
              refine wp_call_spec hTrim ?_
              dsimp only [vals, Arg.val]
              refine ⟨qBuf,
                BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                array64 st.scratchPtr aBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                by rw [hnaToNat]; omega, by rw [hpB, hpQ]; framecalc using hm4, ?_⟩
              refine wp_call_spec hTrim ?_
              dsimp only [vals, Arg.val]
              refine ⟨rBuf,
                BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                array64 st.scratchPtr aBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                by rw [hnbToNat]; omega, by rw [hpB, hpQ, hpR]; framecalc using hm4, ?_⟩
              rw [hnaToNat, hnbToNat]
              let qLen := trimLenLoop qBuf na; let rLen := trimLenLoop rBuf nb
              have hqLenLe : qLen ≤ na := trimLenLoop_le qBuf na
              have hrLenLe : rLen ≤ nb := trimLenLoop_le rBuf nb
              have hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs := by
                rw [limbsVal_trimLenLoop qBuf na (by omega)]; exact hqBufVal
              have hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs := by
                rw [limbsVal_trimLenLoop rBuf nb (by omega)]; exact hrBufVal
              have hqLenToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hrLenToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hanegEq : (BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) &&& 1) =
                  if za < 0 then 1#64 else 0#64 := by
                have h1 := (bv64_hdr_decode (neg := if za < 0 then 1 else 0) hnaMax
                  (by split <;> simp)).1
                rw [h1]; split <;> rfl
              have hbnegEq : (BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) &&& 1) =
                  if zb < 0 then 1#64 else 0#64 := by
                have h1 := (bv64_hdr_decode (neg := if zb < 0 then 1 else 0) hnbMax
                  (by split <;> simp)).1
                rw [h1]; split <;> rfl
              have hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                  array64 st.scratchPtr aBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆
                  R) m4 := by framecalc using hm4
              clear hm4
              wp_unfold
              refine wp_join_group (ts := [])
                (fun _ m' => m' = m4 ∧ ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0)) ?_ ?_
              · rintro _ _ _ ⟨rfl, hnot⟩
                dsimp only [Blocks.get_here, lift2, Arg.val]
                rw [hpB, hpQ, hpR, hanegEq, hbnegEq]
                let Rq0 := array64 st.scratchPtr aBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
                let Rr0 := array64 st.scratchPtr aBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                  array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
                refine wp_divmod_pack_ret
                  (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
                  (s5 := s5) (s6 := s6) (s7 := s7) (qXs := qBuf) (rXs := rBuf)
                  (Rq := Rq0) (Rr := Rr0)
                  hPack hwf hbNe0 hqBit hnaLim hnbLim hfree
                  (by omega) (by omega) (by omega) (by omega) hs5 hs6 hs7
                  (by omega) (by unfold biOpLimbLimit at hnaLim; omega)
                  (by omega) (by unfold biOpLimbLimit at hnbLim; omega)
                  (by rw [hqLenVal, hqSignEq]; simpa only [hnot, ↓reduceIte] using hediv.symm)
                  (by rw [hrLenVal]; simpa only [hnot, ↓reduceIte] using hemod.symm)
                  (fun _ hm' => by dsimp only [Rq0]; framecalc using hm')
                  (fun _ _ _ hm' => by dsimp only [Rq0] at hm'; framecalc using hm')
                  (fun _ _ _ hm' => by
                    dsimp only [Rq0] at hm'; dsimp only [Rr0]; framecalc using hm')
                  (fun _ _ _ hm' => by dsimp only [Rr0] at hm'; framecalc using hm')
                  hm4Clean hOk
              · intro J hJ
                wp_unfold
                rw [hanegEq]
                by_cases haNeg : za < 0
                · simp only [haNeg, ↓reduceIte]
                  refine ⟨fun _ => ⟨fun hr0 => ?_, fun hr0 => ?_⟩, fun h1 => absurd h1 (by decide)⟩
                  · have hrNe0 : za.natAbs % zb.natAbs ≠ 0 := by
                      intro h0; apply hr0
                      have hrZero : trimLenLoop rBuf nb = 0 :=
                        (trimLenLoop_eq_zero_iff rBuf nb (by omega)).mpr (by rw [hrBufVal, h0])
                      rw [hrZero]; rfl
                    have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨haNeg, hrNe0⟩
                    refine wp_call_spec hAdd1 ?_
                    dsimp only [vals, Arg.val]
                    refine ⟨qBuf, s5,
                      BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                      array64 st.scratchPtr aBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                      by rw [hqLenToNat]; omega, by rw [hqLenToNat]; omega,
                      by rw [hqLenToNat]; unfold biOpLimbLimit at hnaLim; omega,
                      by rw [hpB, hpQ, hpR, hpTq]; framecalc using hm4Clean, ?_⟩
                    dsimp only
                    intro tqBuf m5 htqLen htqTn htqVal hm5
                    clear hm4Clean; rw [hpB, hpQ, hpR, hpTq] at hm5
                    rw [hqLenToNat, hqLenVal] at htqTn htqVal ⊢
                    refine wp_call_spec hSub ?_
                    dsimp only [vals, Arg.val]
                    refine ⟨bBuf, rBuf, s6,
                      BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
                      array64 st.scratchPtr aBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
                      by rw [hnbToNat]; omega, by rw [hrLenToNat]; omega,
                      by rw [hnbToNat]; omega,
                      by rw [hnbToNat, hrLenToNat, hbVal, hrLenVal]
                         exact Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)),
                      by rw [hpB, hpQ, hpR, hpTq, hpTr]; framecalc using hm5, ?_⟩
                    dsimp only
                    intro trBuf m6 htrLen htrTn htrVal hm6
                    clear hm5; rw [hpB, hpQ, hpR, hpTq, hpTr] at hm6
                    rw [hnbToNat, hrLenToNat, hbVal, hrLenVal] at htrTn htrVal ⊢
                    rw [hpB, hpQ, hpR, hpTq, hpTr, hbnegEq]
                    rw [show (1#64 : BitVec 64) ^^^ (if zb < 0 then 1#64 else 0#64) =
                        (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) by
                      simp [haNeg]]
                    let Rq1 := array64 st.scratchPtr aBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) trBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
                    let Rr1 := array64 st.scratchPtr aBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
                      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
                    refine wp_divmod_pack_ret
                      (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
                      (s5 := tqBuf) (s6 := trBuf) (s7 := s7) (qXs := tqBuf) (rXs := trBuf)
                      (Rq := Rq1) (Rr := Rr1)
                      hPack hwf hbNe0 hqBit hnaLim hnbLim hfree
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs7
                      (by omega) (by unfold biOpLimbLimit at hnaLim; omega)
                      (by omega) (by unfold biOpLimbLimit at hnbLim; omega)
                      (by rw [htqVal, hqSignEq]
                          have h1 := hediv
                          rw [ite_eq_left_of_eq_true (a := za.natAbs / zb.natAbs + 1)
                            (b := za.natAbs / zb.natAbs) (eq_true hcond)] at h1
                          exact h1.symm)
                      (by rw [htrVal]
                          have h1 := hemod
                          rw [ite_eq_left_of_eq_true (a := zb.natAbs - za.natAbs % zb.natAbs)
                            (b := za.natAbs % zb.natAbs) (eq_true hcond)] at h1
                          exact h1.symm)
                      (fun _ hm' => by dsimp only [Rq1]; framecalc using hm')
                      (fun _ _ _ hm' => by dsimp only [Rq1] at hm'; framecalc using hm')
                      (fun _ _ _ hm' => by
                        dsimp only [Rq1] at hm'; dsimp only [Rr1]; framecalc using hm')
                      (fun _ _ _ hm' => by dsimp only [Rr1] at hm'; framecalc using hm')
                      (by framecalc using hm6) hOk
                  · have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
                      intro ⟨_, h2⟩
                      have hrZero : rLen = 0 := by
                        have := congrArg BitVec.toNat hr0
                        rw [hrLenToNat] at this; exact this
                      have hmod0 : za.natAbs % zb.natAbs = 0 := by rw [← hrLenVal, hrZero]; rfl
                      exact h2 hmod0
                    exact hJ () m4 ⟨rfl, hnot⟩
                · simp only [haNeg, ↓reduceIte]
                  exact ⟨fun h1 => absurd rfl h1, fun _ => hJ () m4 ⟨rfl, fun ⟨h1, _⟩ => haNeg h1⟩⟩

/-! ## 15. `bi_divmod_wp` -/

public section

theorem bi_divmod_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bi_bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biDivModSpec xs m Q X → Func.wp Γ bi_divmod.body xs m Q X := by
  rintro ⟨pool, a, b, remOut, ⟨⟩⟩ m Q X
    ⟨st, za, zb, oldRem, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hZero, hOk⟩
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : na + nb + 2 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, bi_divmod, bi_divmod_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact hZero ((BigInt.Denotes.eq_one_iff hdb).mp hc)
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp hc
        have hden0 : BigInt.Denotes st 1#64 (za.ediv zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 / zb); rw [Int.zero_ediv]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        have hrem0 : BigInt.Denotes st 1#64 (za.emod zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 % zb); rw [Int.zero_emod]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        refine wp_join_group (ts := []) (fun _ m' =>
            ∃ rh, (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st rh (za.emod zb)) ∧
              (BiPool.At pool st ⋆ optCell64 remOut rh ⋆ R) m') ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨rh, hrh, hm1⟩
          dsimp only [Blocks.get_here]
          sym =>
            fsteps
            ftactic =>
              exact hOk hbNe0 1#64 rh st m1 hwf (PoolState.Extends.refl st) (by split <;> omega)
                (by decide) hden0 hrh hm1
        · intro J hJ
          sym =>
            fsteps
            · ftactic =>
                have hne : remOut ≠ 0#64 := hc
                unfold optCell64 at hm; simp only [hne, ↓reduceIte] at hm
                sym =>
                  fsteps
                  ftactic =>
                    rename_i m1 hm1
                    refine ⟨1#64, fun _ => ⟨by decide, hrem0⟩, ?_⟩
                    unfold optCell64; simp only [hne, ↓reduceIte]; framecalc using hm1
            · ftactic => exact ⟨oldRem, fun h => absurd hc h, hm⟩
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by bv_omega
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        have hna1 : na = 1 := by
          change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 := by
          change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
        have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia
            have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64])
              (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1, hamagEq⟩
              subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2, hbmagEq⟩
                subst m2; dsimp only [Blocks.get_here]
                have hbmagNe0 : bmag ≠ 0#64 := by
                  intro h0; have := congrArg BitVec.toNat h0
                  rw [hbmagEq] at this; exact hbNe0 (Int.natAbs_eq_zero.mp this)
                have hq0Nat : (amag / bmag).toNat = za.natAbs / zb.natAbs := by
                  rw [BitVec.toNat_udiv, hamagEq, hbmagEq]
                have hr0Nat : (amag % bmag).toNat = za.natAbs % zb.natAbs := by
                  rw [BitVec.toNat_umod, hamagEq, hbmagEq]
                have hqnEq : (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64) =
                    (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
                  rw [haneg, hbneg]
                refine wp_udiv_of hbmagNe0 ?_
                refine wp_urem_of hbmagNe0 ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i64, i64])
                      (fun mv m' => m' = m ∧
                        mv.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
                          za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs) ∧
                        mv.2.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
                          zb.natAbs - za.natAbs % zb.natAbs else za.natAbs % zb.natAbs)) ?_ ?_
                    · rintro _ ⟨qMag, rVal, ⟨⟩⟩ m3 ⟨hm3, hqMagEq, hrValEq⟩
                      subst m3; dsimp only [Blocks.get_here]
                      refine wp_call_spec hMag1 ?_
                      dsimp only [vals, Arg.val, lift2]
                      unfold BiPool.At at hm
                      refine ⟨st, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
                        hwf,
                        by change ((encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)) =
                            0#64 ∨ ((encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)) =
                            1#64
                           rw [hqnEq]; exact hqBit,
                        by unfold PoolState.freeLimbs; omega,
                        by framecalc using hm, ?_⟩
                      dsimp only
                      intro qh st1 m4 hwf1' hExt1 hlen1 hscr1 hqNe hqDen hm4
                      have hqZ : (if ((encodeInline za >>> 63#64) ^^^
                            (encodeInline zb >>> 63#64)) = 0#64 then
                          (qMag.toNat : Int) else -(qMag.toNat : Int)) = za.ediv zb := by
                        rw [hqnEq, hqSignEq, hqMagEq]; exact hediv.symm
                      have hqDen' : BigInt.Denotes st1 qh (za.ediv zb) := by
                        change BigInt.Denotes st1 qh
                          (if ((encodeInline za >>> 63#64) ^^^
                              (encodeInline zb >>> 63#64)) = 0#64 then
                            (qMag.toNat : Int) else -(qMag.toNat : Int)) at hqDen
                        rwa [hqZ] at hqDen
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := []) (fun _ m' => Q (qh, ()) m')
                            (fun _ _ _ h => h) ?_
                          intro J hJ
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hremNe : remOut ≠ 0#64 := hc
                                refine wp_call_spec hMag1 ?_
                                dsimp only [vals, Arg.val]
                                refine ⟨st1, array64 st.scratchPtr st.scratch ⋆
                                  optCell64 remOut oldRem ⋆ R, hwf1', Or.inl rfl,
                                  by unfold PoolState.freeLimbs; have := hExt1.2.2.1; omega,
                                  by framecalc using hm4, ?_⟩
                                dsimp only
                                intro rh st2 m5 hwf2' hExt2 hlen2 hscr2 hrNe hrDen hm5
                                simp only [hrValEq, ← hemod] at hrDen
                                unfold optCell64 at hm5; simp only [hremNe, ↓reduceIte] at hm5
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m6 hm6
                                    have hExt12 := PoolState.Extends.trans hExt1 hExt2
                                    have hqDen2 := BigInt.Denotes.mono hExt2 hqDen'
                                    refine hOk hbNe0 qh rh st2 m6 hwf2' hExt12
                                      (by simp only [hremNe, ↓reduceIte]; omega)
                                      hqNe hqDen2 (fun _ => ⟨hrNe, hrDen⟩) ?_
                                    unfold BiPool.At optCell64
                                    simp only [hremNe, ↓reduceIte]
                                    rw [hExt12.2.1, hscr2, hscr1]; framecalc using hm6
                            · ftactic =>
                                have hrem0 : remOut = 0#64 := hc
                                refine hOk hbNe0 qh oldRem st1 m4 hwf1' hExt1
                                  (by simp only [hrem0, ↓reduceIte]; omega)
                                  hqNe hqDen' (fun h => absurd hrem0 h) ?_
                                unfold BiPool.At; rw [hExt1.2.1, hscr1]; framecalc using hm4
                    · intro J hJ
                      sym =>
                        fsteps
                        · ftactic =>
                            have hanegT : za < 0 := by
                              by_cases h : za < 0
                              · exact h
                              · have hne : ¬ encodeInline za >>> 63#64 = 0#64 := by assumption
                                rw [haneg] at hne; simp only [h, ↓reduceIte] at hne
                                exact False.elim (hne trivial)
                            have hr0Ne : za.natAbs % zb.natAbs ≠ 0 := by
                              intro h0; apply hc
                              apply BitVec.eq_of_toNat_eq; rw [hr0Nat, h0]; rfl
                            have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨hanegT, hr0Ne⟩
                            have hq1 : (amag / bmag + 1#64).toNat = za.natAbs / zb.natAbs + 1 := by
                              rw [BitVec.toNat_add, hq0Nat, show (1#64).toNat = 1 from rfl]
                              unfold isInlineInt at hia
                              have := Nat.div_le_self za.natAbs zb.natAbs
                              rw [Nat.mod_eq_of_lt (by omega)]
                            have hr1 : (bmag - amag % bmag).toNat =
                                zb.natAbs - za.natAbs % zb.natAbs := by
                              have hlt : (amag % bmag).toNat < bmag.toNat := by
                                rw [hr0Nat, hbmagEq]
                                exact Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)
                              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt)),
                                hbmagEq, hr0Nat]
                            exact ⟨rfl, by simp only [hcond]; exact hq1,
                              by simp only [hcond]; exact hr1⟩
                        · ftactic =>
                            have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
                              intro ⟨_, h2⟩
                              have := congrArg BitVec.toNat hc; rw [hr0Nat] at this; exact h2 this
                            exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                              by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩
                        · ftactic =>
                            have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
                              intro ⟨h1, _⟩
                              change encodeInline za >>> 63#64 = 0#64 at hc
                              rw [haneg] at hc; simp only [h1, ↓reduceIte] at hc
                              exact absurd hc (by decide)
                            exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                              by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hneg : zb < 0 := by
                        by_cases h : zb < 0
                        · exact h
                        · change ¬ encodeInline zb >>> 63#64 = 0#64 at hc
                          rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                          exact False.elim (hc trivial)
                      exact ⟨rfl, by
                        change (0#64 - ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit))).toNat = zb.natAbs
                        simpa only [hneg, ↓reduceIte] using hbmag⟩
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hnn : ¬ zb < 0 := fun h => by
                        change encodeInline zb >>> 63#64 = 0#64 at hc
                        rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact absurd hc (by decide)
                      exact ⟨rfl, by
                        change ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit)).toNat = zb.natAbs
                        simpa only [hnn, ↓reduceIte] using hbmag⟩
            · intro J hJ
              sym =>
                fsteps
                · ftactic =>
                    have hneg : za < 0 := by
                      by_cases h : za < 0
                      · exact h
                      · change ¬ encodeInline za >>> 63#64 = 0#64 at hc
                        rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact False.elim (hc trivial)
                    exact ⟨rfl, by
                      change (0#64 - ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit))).toNat = za.natAbs
                      simpa only [hneg, ↓reduceIte] using hamag⟩
                · ftactic =>
                    have hnn : ¬ za < 0 := fun h => by
                      change encodeInline za >>> 63#64 = 0#64 at hc
                      rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                      exact absurd hc (by decide)
                    exact ⟨rfl, by
                      change ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit)).toNat = za.natAbs
                      simpa only [hnn, ↓reduceIte] using hamag⟩
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        exact bi_divmod_general_wp hLen hUnpack hDiv hTrim hAdd1 hSub hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm (hOk hbNe0)

end

/-- Private helper for the multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_loop_wp {Γ : Env}
    (hDiv : Γ.Has "bi_bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb : Int}
    {u0Buf v0Buf s3 s4 s5 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (haNe0 : za ≠ 0) (_hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : max (biLimbs za) (biLimbs zb) + 1 ≤ st.freeLimbs)
    (hu0L : u0Buf.length = max (biLimbs za) (biLimbs zb))
    (hv0L : v0Buf.length = max (biLimbs za) (biLimbs zb))
    (hs3 : s3.length = max (biLimbs za) (biLimbs zb))
    (hs4 : s4.length = max (biLimbs za) (biLimbs zb))
    (hs5 : 4 * max (biLimbs za) (biLimbs zb) + s5.length = st.scratch.length)
    (hu0Val : limbsVal (u0Buf.take (biLimbs za)) = za.natAbs)
    (hv0Val : limbsVal (v0Buf.take (biLimbs zb)) = zb.natAbs)
    (hv0Top : 0 < biLimbs zb → v0Buf[biLimbs zb - 1]! ≠ 0#64)
    (hm3 : (BiPool.LimbsAt pool st ⋆
        array64 st.scratchPtr u0Buf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * max (biLimbs za) (biLimbs zb))) v0Buf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * max (biLimbs za) (biLimbs zb)))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * max (biLimbs za) (biLimbs zb)))) s4 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * max (biLimbs za) (biLimbs zb)))) s5 ⋆
        R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
    let pV := st.scratchPtr + BitVec.ofNat 64 (8 * maxn)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))
    wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun puv =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
        (Arg.var puv.snd.fst, Arg.imm 0, PUnit.unit)) fun p_17 =>
      Expr.jnz (Arg.var p_17.fst)
        (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bi_bn_divmod"
          (Arg.var st.scratchPtr, Arg.var puv.fst, Arg.var pV, Arg.var puv.snd.fst,
           Arg.var pQ, Arg.var pR, PUnit.unit) fun _ =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
          (Arg.var pR, Arg.var puv.snd.fst, PUnit.unit) fun p_18 =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var st.scratchPtr, Arg.var pV, Arg.var puv.snd.fst, PUnit.unit) fun _ =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var pV, Arg.var pR, Arg.var p_18.fst, PUnit.unit) fun _ =>
        Expr.jump Js.fst (Arg.var puv.snd.fst, Arg.var p_18.fst, PUnit.unit))
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
          (Arg.var pool, Arg.imm 0, Arg.var st.scratchPtr, Arg.var puv.fst, PUnit.unit) fun pr =>
        Expr.ret (Arg.var pr.fst, PUnit.unit)))
      Blocks.nil) fun Js =>
      Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 na), Arg.var (BitVec.ofNat 64 nb), PUnit.unit))
      m3 := by
  dsimp only
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  refine wp_loop_group (fun n uv ml =>
    ∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
      uBuf.length = maxn ∧ vBuf.length = maxn ∧
      qBuf.length = maxn ∧ rBuf.length = maxn ∧
      0 < uv.1.toNat ∧ uv.1.toNat ≤ maxn ∧ uv.2.1.toNat ≤ maxn ∧
      (0 < uv.2.1.toNat → vBuf[uv.2.1.toNat - 1]! ≠ 0#64) ∧
      limbsVal (vBuf.take uv.2.1.toNat) = n ∧
      Nat.gcd (limbsVal (uBuf.take uv.1.toNat))
        (limbsVal (vBuf.take uv.2.1.toNat)) = Nat.gcd za.natAbs zb.natAbs ∧
      (BiPool.LimbsAt pool st ⋆
       array64 st.scratchPtr uBuf ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R) ml)
    ?_ ?_
  · rintro J n ⟨nu, nv, ⟨⟩⟩ ml hBack
      ⟨uBuf, vBuf, qBuf, rBuf, huL, hvL, hqL, hrL, hnuPos, hnuLe, hnvLe,
       hvTop, hvEqN, hgcd, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hnuPos hnuLe hnvLe hvTop hvEqN hgcd
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hnvPos : 0 < nv.toNat := by bv_omega
          have hvPos : 0 < limbsVal (vBuf.take nv.toNat) :=
            limbsVal_pos_of_nonzero_last hnvPos (by omega) (hvTop hnvPos)
          refine wp_call_spec hDiv ?_
          dsimp only [vals, Arg.val]
          refine ⟨uBuf, vBuf, qBuf, rBuf,
            BiPool.LimbsAt pool st ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hnuPos, hnvPos, by omega, by omega, by omega, by omega,
            hvTop hnvPos, by framecalc using hml, ?_⟩
          dsimp only
          intro qBuf' rBuf' m4 hqL' hrL' _ hrVal hm4
          clear hml
          refine wp_call_spec hTrim ?_
          dsimp only [vals, Arg.val]
          refine ⟨rBuf',
            BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            by omega, by framecalc using hm4, ?_⟩
          let nr := trimLenLoop rBuf' nv.toNat
          have hnrLe : nr ≤ nv.toNat := trimLenLoop_le rBuf' nv.toNat
          have hnrToNat : (BitVec.ofNat 64 nr).toNat = nr := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              unfold biOpLimbLimit at hnaLim hnbLim; omega)]
          refine wp_call_spec hCopy ?_
          dsimp only [vals, Arg.val]
          refine ⟨uBuf, vBuf,
            BiPool.LimbsAt pool st ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            by omega, by omega, by framecalc using hm4, ?_⟩
          intro m5 hm5
          clear hm4
          let uBuf' := vBuf.take nv.toNat ++ uBuf.drop nv.toNat
          have hu'L : uBuf'.length = maxn := by
            simp [uBuf', List.length_take, List.length_drop, huL, hvL]; omega
          refine wp_call_spec hCopy ?_
          dsimp only [vals, Arg.val]
          refine ⟨vBuf, rBuf',
            BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf' ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            by rw [hnrToNat]; omega, by rw [hnrToNat]; omega, by framecalc using hm5, ?_⟩
          intro m6 hm6
          clear hm5
          let vBuf' := rBuf'.take nr ++ vBuf.drop nr
          have hv'L : vBuf'.length = maxn := by
            simp [vBuf', List.length_take, List.length_drop, hvL, hrL', hrL]; omega
          have hu'Tk : uBuf'.take nv.toNat = vBuf.take nv.toNat := by
            dsimp only [uBuf']
            rw [List.take_append_of_le_length (by simp [List.length_take, hvL]; omega),
              List.take_take, Nat.min_self]
          have hv'Tk : vBuf'.take nr = rBuf'.take nr := by
            dsimp only [vBuf']
            rw [List.take_append_of_le_length (by simp [List.length_take, hrL', hrL]; omega),
              List.take_take, Nat.min_self]
          have hv'Val : limbsVal (vBuf'.take nr) =
              limbsVal (uBuf.take nu.toNat) % limbsVal (vBuf.take nv.toNat) := by
            rw [hv'Tk, limbsVal_trimLenLoop rBuf' nv.toNat (by omega), hrVal]
          have hltN : limbsVal (vBuf'.take nr) < n := by
            rw [hv'Val, ← hvEqN]; exact Nat.mod_lt _ hvPos
          have hv'Top : 0 < nr → vBuf'[nr - 1]! ≠ 0#64 := by
            intro hpos
            have hlt1 : nr - 1 < (rBuf'.take nr).length := by
              simp [List.length_take, hrL', hrL]; omega
            have hg : vBuf'[nr - 1]! = rBuf'[nr - 1]! := by
              rw [getElem!_pos vBuf' (nr - 1) (by omega),
                getElem!_pos rBuf' (nr - 1) (by omega)]
              dsimp only [vBuf']
              rw [List.getElem_append_left hlt1, List.getElem_take]
            rw [hg]; exact trimLenLoop_nonzero rBuf' nv.toNat hpos
          dsimp only [wp]
          refine hBack (limbsVal (vBuf'.take nr)) (nv, BitVec.ofNat 64 nr, ()) m6 hltN
            ⟨uBuf', vBuf', qBuf', rBuf', hu'L, hv'L, by omega, by omega,
             hnvPos, hnvLe, by rw [hnrToNat]; omega,
             by rw [hnrToNat]; exact hv'Top, by rw [hnrToNat],
             by rw [hnrToNat, hu'Tk, hv'Val, nat_gcd_step, hgcd],
             by rw [hnrToNat] at hm6; framecalc using hm6⟩
      · ftactic =>
          have hnv0' : nv.toNat = 0 := by bv_omega
          have huVal : limbsVal (uBuf.take nu.toNat) = Nat.gcd za.natAbs zb.natAbs := by
            rw [← hgcd, hnv0', List.take_zero, limbsVal, Nat.gcd_zero_right]
          have hgcdLimbs : biLimbs (Nat.gcd za.natAbs zb.natAbs : Int) ≤ maxn :=
            biLimbs_gcd_le za zb
          have hgcdMax : biLimbs (Nat.gcd za.natAbs zb.natAbs : Int) < biMaxLimbs := by
            unfold biOpLimbLimit at hnaLim hnbLim; unfold biMaxLimbs; omega
          have h00 : ((0 : BitVec 64) = 0#64) = True := by decide
          refine wp_call_spec hPack ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, uBuf,
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, Or.inl rfl, by omega,
            by simp only [huVal, h00, ↓reduceIte]; exact hgcdMax,
            by simp only [huVal, h00, ↓reduceIte]; unfold PoolState.freeLimbs; omega,
            by framecalc using hml, ?_⟩
          dsimp only
          intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
          simp only [huVal, h00, ↓reduceIte] at hlen' hden'
          let scr' := uBuf ++ vBuf ++ qBuf ++ rBuf ++ s5
          have hscr'Len : scr'.length = st.scratch.length := by
            simp only [scr', List.length_append, huL, hvL, hqL, hrL]; omega
          let st'' : PoolState := { st' with scratch := scr' }
          have hwf'' : st''.Wf := ⟨hwf'.1, hwf'.2.1, by dsimp [st'']; omega⟩
          have hExt'' : st.Extends st'' :=
            ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp [st'']; exact hscr'Len,
             hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
          have hden'' : BigInt.Denotes st'' res (Nat.gcd za.natAbs zb.natAbs : Int) :=
            BigInt.Denotes.mono (st := st') (st' := st'')
              ⟨rfl, rfl, rfl, by dsimp [st'']; rw [hscr'Len, hscrEq], Nat.le_refl _, rfl⟩ hden'
          refine hQ res st'' m' hwf'' hExt'' (by dsimp [st'']; change _ ≤ st.len + maxn + 1; omega)
            hne' hden'' ?_
          unfold BiPool.LimbsAt at hm'
          unfold BiPool.At BiPool.LimbsAt
          dsimp only [st'']
          rw [hExt.2.1, hExt.2.2.2.1] at hm'
          rw [hExt.2.1, hscr'Len]
          have hjn := array64_join5 st.scratchPtr uBuf vBuf qBuf rBuf s5
            maxn maxn maxn maxn huL hvL hqL hrL
          rw [show maxn + maxn = 2 * maxn by omega,
            show 2 * maxn + maxn = 3 * maxn by omega,
            show 3 * maxn + maxn = 4 * maxn by omega] at hjn
          rw [← hjn]; framecalc using hm'
  · intro J hJ
    dsimp only [wp]
    refine hJ (limbsVal (v0Buf.take nb)) (BitVec.ofNat 64 na, BitVec.ofNat 64 nb, ()) m3
      ⟨u0Buf, v0Buf, s3, s4, hu0L, hv0L, hs3, hs4,
       by rw [hnaToNat]; exact hnaPos,
       by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
       by rw [hnbToNat]; exact hv0Top, by rw [hnbToNat],
       by rw [hnaToNat, hnbToNat, hu0Val, hv0Val], hm3⟩

/-- Private helper for the general multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bi_bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : max (biLimbs za) (biLimbs zb) + 1 ≤ st.freeLimbs)
    (hscr : 4 * max (biLimbs za) (biLimbs zb) ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var a, PUnit.unit) fun p =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var b, PUnit.unit) fun p_1 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pm =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var pm.fst, Arg.imm 268435455, PUnit.unit)) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
          (Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.imm 4, Arg.var pm.fst, PUnit.unit)) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var pool, Arg.imm 32, PUnit.unit)) fun p_4 =>
          Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
            (Arg.var p_3.fst, Arg.var ld, PUnit.unit)) fun p_5 =>
          Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
            (Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var pool, Arg.imm 24, PUnit.unit)) fun p_6 =>
            Expr.load (Ty.bits 64) (Arg.var p_6.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_7 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var ld, Arg.var p_7.fst, PUnit.unit)) fun p_8 =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var p_8.fst, Arg.var p_9.fst, PUnit.unit)) fun p_10 =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var p_10.fst, Arg.var p_11.fst, PUnit.unit)) fun p_12 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
              (Arg.var pool, Arg.var a, Arg.var ld, PUnit.unit) fun p_13 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
              (Arg.var pool, Arg.var b, Arg.var p_8.fst, PUnit.unit) fun p_14 =>
            Expr.let_ (Op.mk (OpCode.lshr (Ty.bits 64))
              (Arg.var p_13.fst, Arg.imm 1, PUnit.unit)) fun p_15 =>
            Expr.let_ (Op.mk (OpCode.lshr (Ty.bits 64))
              (Arg.var p_14.fst, Arg.imm 1, PUnit.unit)) fun p_16 =>
            Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun puv =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
                (Arg.var puv.snd.fst, Arg.imm 0, PUnit.unit)) fun p_17 =>
              Expr.jnz (Arg.var p_17.fst)
                (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bi_bn_divmod"
                  (Arg.var ld, Arg.var puv.fst, Arg.var p_8.fst, Arg.var puv.snd.fst,
                   Arg.var p_10.fst, Arg.var p_12.fst, PUnit.unit) fun _ =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                  (Arg.var p_12.fst, Arg.var puv.snd.fst, PUnit.unit) fun p_18 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (Arg.var ld, Arg.var p_8.fst, Arg.var puv.snd.fst, PUnit.unit) fun _ =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (Arg.var p_8.fst, Arg.var p_12.fst, Arg.var p_18.fst, PUnit.unit) fun _ =>
                Expr.jump Js.fst (Arg.var puv.snd.fst, Arg.var p_18.fst, PUnit.unit))
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
                  (Arg.var pool, Arg.imm 0, Arg.var ld, Arg.var puv.fst, PUnit.unit) fun pr =>
                Expr.ret (Arg.var pr.fst, PUnit.unit)))
              Blocks.nil) fun Js =>
              Expr.jump Js.fst (Arg.var p_15.fst, Arg.var p_16.fst, PUnit.unit))))
        Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit)) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
          (Expr.jump Js.fst (Arg.var p_1.fst, PUnit.unit))) m := by
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hm, ?_⟩
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  refine wp_join_group (ts := [i64])
    (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
  · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
    subst m1; subst hmv; dsimp only [Blocks.get_here]
    have hmaxToNat : (BitVec.ofNat 64 maxn).toNat = maxn := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim hnbLim; omega)]
    unfold BiPool.At BiPool.LimbsAt at hm
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; unfold biOpLimbLimit at hnaLim hnbLim; bv_omega
      · ftactic =>
          let s1 := st.scratch.take maxn
          let s2 := (st.scratch.drop maxn).take maxn
          let s3 := (st.scratch.drop (2 * maxn)).take maxn
          let s4 := (st.scratch.drop (3 * maxn)).take maxn
          let s5 := st.scratch.drop (4 * maxn)
          have hs1 : s1.length = maxn := List.length_take_of_le (by omega)
          have hs2 : s2.length = maxn := by simp [s2, List.length_take, List.length_drop]; omega
          have hs3 : s3.length = maxn := by simp [s3, List.length_take, List.length_drop]; omega
          have hs4 : s4.length = maxn := by simp [s4, List.length_take, List.length_drop]; omega
          have hs5 : 4 * maxn + s5.length = st.scratch.length := by
            simp [s5, List.length_drop]; omega
          have hsp5 : array64 st.scratchPtr st.scratch =
              (array64 st.scratchPtr s1 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5) := by
            have h := array64_split5 st.scratchPtr st.scratch maxn maxn maxn maxn (by omega)
            rw [show maxn + maxn = 2 * maxn by omega,
              show 2 * maxn + maxn = 3 * maxn by omega,
              show 3 * maxn + maxn = 4 * maxn by omega] at h
            exact h
          have hlimM : maxn < 2 ^ 58 := by unfold biOpLimbLimit at hnaLim hnbLim; omega
          have hpV : st.scratchPtr + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * maxn) := bv64_ptr_mul8 st.scratchPtr hlimM
          have hpQ : st.scratchPtr + BitVec.ofNat 64 (8 * maxn) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr maxn maxn hlimM hlimM]; congr 2; omega
          have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr (2 * maxn) maxn (by omega) hlimM]; congr 2; omega
          refine wp_call_spec hUnpack ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, za, s1,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hda, by omega, by rw [hsp5] at hm; framecalc using hm, ?_⟩
          intro u0Buf m2 hu0Len hu0Val _ hm2
          refine wp_call_spec hUnpack ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, zb, s2,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 st.scratchPtr u0Buf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hdb, by omega, by rw [hpV]; framecalc using hm2, ?_⟩
          intro v0Buf m3 hv0Len hv0Val hv0Top hm3
          dsimp only; clear hm hm2; rw [hpV] at hm3
          have hnu0 : (BitVec.ofNat 64 (2 * na + if za < 0 then 1 else 0) >>> 1) =
              BitVec.ofNat 64 na :=
            (bv64_hdr_decode (neg := if za < 0 then 1 else 0) hnaMax (by split <;> simp)).2
          have hnv0 : (BitVec.ofNat 64 (2 * nb + if zb < 0 then 1 else 0) >>> 1) =
              BitVec.ofNat 64 nb :=
            (bv64_hdr_decode (neg := if zb < 0 then 1 else 0) hnbMax (by split <;> simp)).2
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hpV, hpQ, hpR, hnu0, hnv0]
              exact bi_gcd_loop_wp hDiv hTrim hCopy hPack hwf haNe0 hbNe0 hnaLim hnbLim hfree
                (by omega) (by omega) hs3 hs4 hs5 hu0Val hv0Val hv0Top
                (by unfold BiPool.LimbsAt; framecalc using hm3) hQ
  · intro J hJ
    sym =>
      fsteps
      · ftactic =>
          have hgt : nb < na := by bv_omega
          exact ⟨rfl, by congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
      · ftactic =>
          have hle : na ≤ nb := by bv_omega
          exact ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

/-! ## 16. `bi_gcd_wp` -/

public section

theorem bi_gcd_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bi_bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biGcdSpec xs m Q X → Func.wp Γ bi_gcd.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, bi_gcd, bi_gcd_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        have hden0 : BigInt.Denotes st 1#64 (Nat.gcd za.natAbs zb.natAbs : Int) := by
          rw [ha0, hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide) hden0 hm
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hnbLe : nb ≤ maxn := Nat.le_max_right _ _
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ
        refine wp_call_spec hIsNeg ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        sym =>
          fsteps
          · ftactic =>
              have hlt : zb < 0 := by
                by_cases h : zb < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -zb := by
                rw [ha0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]; omega
              refine wp_call_spec hNeg ?_
              dsimp only [vals, Arg.val]
              refine ⟨st, zb, R, hwf, hdb,
                by unfold PoolState.freeLimbs; change nb + 1 ≤ _; omega, hm, ?_⟩
              intro res st' m' hwf' hExt hlen' hne' hden' hm'
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt (by omega) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ zb < 0 := fun h => by
                simp only [h, ↓reduceIte] at hc; exact absurd hc (by decide)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = zb := by
                rw [ha0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]; omega
              have hden'' : BigInt.Denotes st b (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hQ b st m hwf (PoolState.Extends.refl st) (by omega)
                (BigInt.Denotes.ne_zero hdb) hden'' hm
    · ftactic =>
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        have hnaLe : na ≤ maxn := Nat.le_max_left _ _
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ
        refine wp_call_spec hIsNeg ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩
        sym =>
          fsteps
          · ftactic =>
              have hlt : za < 0 := by
                by_cases h : za < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -za := by
                rw [hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_right]; omega
              refine wp_call_spec hNeg ?_
              dsimp only [vals, Arg.val]
              refine ⟨st, za, R, hwf, hda,
                by unfold PoolState.freeLimbs; change na + 1 ≤ _; omega, hm, ?_⟩
              intro res st' m' hwf' hExt hlen' hne' hden' hm'
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt (by omega) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ za < 0 := fun h => by
                simp only [h, ↓reduceIte] at hc; exact absurd hc (by decide)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = za := by
                rw [hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_right]; omega
              have hden'' : BigInt.Denotes st a (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
                (BigInt.Denotes.ne_zero hda) hden'' hm
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by bv_omega
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        have hna1 : na = 1 := by
          change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 := by
          change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia
            have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64])
              (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨u0, ⟨⟩⟩ m1 ⟨hm1, hu0⟩
              subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨v0, ⟨⟩⟩ m2 ⟨hm2, hv0⟩
                subst m2; dsimp only [Blocks.get_here]
                refine wp_loop_inv
                  (fun uv m' => m' = m ∧ Nat.gcd uv.1.toNat uv.2.1.toNat =
                    Nat.gcd za.natAbs zb.natAbs)
                  (fun uv _ => uv.2.1.toNat) ?_ ?_
                · intro J hJ
                  dsimp only [wp]
                  exact hJ (u0, v0, ()) m ⟨rfl, by rw [hu0, hv0]⟩
                · rintro J ⟨u, v, ⟨⟩⟩ m3 ⟨hm3, hgcd⟩ hBack
                  subst m3; dsimp only [Blocks.get_here]
                  dsimp only at hgcd
                  wp_unfold
                  constructor
                  · intro hvNe0
                    have hvNe : v ≠ 0#64 := hvNe0
                    have hvPos : 0 < v.toNat := by
                      by_cases h0 : v.toNat = 0
                      · exact absurd (BitVec.eq_of_toNat_eq h0) hvNe
                      · omega
                    refine wp_urem_of hvNe ?_
                    dsimp only [wp]
                    refine hBack (v, u % v, ()) m ?_ ⟨rfl, ?_⟩
                    · dsimp only; rw [BitVec.toNat_umod]; exact Nat.mod_lt u.toNat hvPos
                    · dsimp only; rw [BitVec.toNat_umod, nat_gcd_step, hgcd]
                  · intro hvEq0
                    have hv0 : v = 0#64 := hvEq0
                    have hv0' : v.toNat = 0 := by rw [hv0]; rfl
                    have huEq : u.toNat = Nat.gcd za.natAbs zb.natAbs := by
                      rw [← hgcd, hv0', Nat.gcd_zero_right]
                    refine wp_call_spec hMag1 ?_
                    dsimp only [vals, Arg.val]
                    unfold BiPool.At at hm
                    refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
                      by unfold PoolState.freeLimbs; change 2 ≤ _; omega,
                      by framecalc using hm, ?_⟩
                    dsimp only
                    intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
                    simp only [huEq] at hden'
                    refine hQ res st' m' hwf' hExt (by omega) hne' hden' ?_
                    unfold BiPool.At; rw [hExt.2.1, hscr']; framecalc using hm'
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hneg : zb < 0 := by
                        by_cases h : zb < 0
                        · exact h
                        · change ¬ encodeInline zb >>> 63#64 = 0#64 at hc
                          rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                          exact False.elim (hc trivial)
                      exact ⟨rfl, by
                        change (0#64 - ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit))).toNat = zb.natAbs
                        simpa only [hneg, ↓reduceIte] using hbmag⟩
                  · ftactic =>
                      dsimp only [lift2] at hc ⊢
                      have hnn : ¬ zb < 0 := fun h => by
                        change encodeInline zb >>> 63#64 = 0#64 at hc
                        rw [hbneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact absurd hc (by decide)
                      exact ⟨rfl, by
                        change ((encodeInline zb >>> 1#64) |||
                          (encodeInline zb &&& biSignBit)).toNat = zb.natAbs
                        simpa only [hnn, ↓reduceIte] using hbmag⟩
            · intro J hJ
              sym =>
                fsteps
                · ftactic =>
                    have hneg : za < 0 := by
                      by_cases h : za < 0
                      · exact h
                      · change ¬ encodeInline za >>> 63#64 = 0#64 at hc
                        rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                        exact False.elim (hc trivial)
                    exact ⟨rfl, by
                      change (0#64 - ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit))).toNat = za.natAbs
                      simpa only [hneg, ↓reduceIte] using hamag⟩
                · ftactic =>
                    have hnn : ¬ za < 0 := fun h => by
                      change encodeInline za >>> 63#64 = 0#64 at hc
                      rw [haneg] at hc; simp only [h, ↓reduceIte] at hc
                      exact absurd hc (by decide)
                    exact ⟨rfl, by
                      change ((encodeInline za >>> 1#64) |||
                        (encodeInline za &&& biSignBit)).toNat = za.natAbs
                      simpa only [hnn, ↓reduceIte] using hamag⟩
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; bv_omega
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; bv_omega
        exact bi_gcd_general_wp hLen hUnpack hDiv hTrim hCopy hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm hQ

end

end LeanQbe.T.Std.BigNum.Proofs
