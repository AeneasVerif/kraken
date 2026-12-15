/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proofs for `BigInt` Add / Sub / Mul (`Proofs/BigIntAddMul.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_add_core`, `bi_add`, `bi_sub`, `bi_mul`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Arithmetic, BitVec & Scratch-Join Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem opLim_lt58 {k : Nat} (h : k ≤ biOpLimbLimit) : k < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (d_true rfl)
private theorem opLim_lt64 {k : Nat} (h : k ≤ biOpLimbLimit) : k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (d_true rfl)
private theorem opLim_toNat {k : Nat} (h : k ≤ biOpLimbLimit) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (opLim_lt64 h)]
private theorem add_le_of_le_sub {a b c : Nat} (h : a ≤ c - b) (hbc : b ≤ c) : b + a ≤ c := by
  have := Nat.add_le_add_left h b; rwa [Nat.add_sub_of_le hbc] at this
private theorem le_sub_of_add_le_l {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le (Nat.add_comm a b ▸ h)
private theorem int_eq_neg_natAbs {z : Int} (h : z < 0) : z = -(z.natAbs : Int) := by
  cases z with
  | ofNat _ => exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg _))
  | negSucc _ => rfl
private theorem int_natAbs_eq_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  have := congrArg Neg.neg (int_eq_neg_natAbs h); rw [Int.neg_neg] at this; exact this.symm
private theorem int_lt_of_le_ne {a b : Int} (h : a ≤ b) (hne : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le h).resolve_right hne
private theorem den_ne0 {st : PoolState} {a : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st a z) (hne : a ≠ 1#64) : z ≠ 0 :=
  fun h => hne ((BigInt.Denotes.eq_one_iff hd).mpr h)
private theorem bv64_hdr_sign_bit {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1) = if z < 0 then 1#64 else 0#64 := by
  by_cases h : z < 0 <;> simp only [h, ↓reduceIte]
  · exact (bv64_hdr_decode (neg := 1) hn (Or.inr rfl)).1
  · exact (bv64_hdr_decode (neg := 0) hn (Or.inl rfl)).1

private theorem bi_sign_bit_xor {z : Int} (hz : z ≠ 0) {flipB : BitVec 64}
    (hf : flipB = 0#64 ∨ flipB = 1#64) :
    let z' := if flipB = 0#64 then z else -z
    ((if z < 0 then 1#64 else 0#64) ^^^ flipB) = (if z' < 0 then 1#64 else 0#64) := by
  dsimp only; rcases hf with rfl | rfl
  · simp only [↓reduceIte]; by_cases h : z < 0 <;> simp only [h, ↓reduceIte] <;> exact d_true rfl
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    by_cases h : z < 0
    · simp only [h, Int.not_lt.mpr (Int.le_of_lt (Int.neg_pos_of_neg h)),
        ↓reduceIte]; exact d_true rfl
    · have hlt0 : -z < 0 := Int.neg_lt_neg (int_lt_of_le_ne (Int.not_lt.mp h) hz.symm)
      simp only [h, hlt0, ↓reduceIte]; exact d_true rfl

private theorem bi_add_same_sign_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) = (if zb' < 0 then 1#64 else 0#64)) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then ((za.natAbs + zb'.natAbs : Nat) : Int)
      else -((za.natAbs + zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    rw [Int.natCast_add, Int.neg_add, ← int_eq_neg_natAbs ha, ← int_eq_neg_natAbs hb]
  · exact absurd hs (d_true rfl)
  · exact absurd hs (d_true rfl)
  · rw [Int.natCast_add, Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      Int.natAbs_of_nonneg (Int.not_lt.mp hb)]

private theorem bi_add_opp_sign_eq_zero (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (heq : za.natAbs = zb'.natAbs) : za + zb' = 0 := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs
  · exact absurd rfl hs
  · rw [int_eq_neg_natAbs ha, ← Int.natAbs_of_nonneg (Int.not_lt.mp hb), heq, Int.add_left_neg]
  · rw [← Int.natAbs_of_nonneg (Int.not_lt.mp ha), int_eq_neg_natAbs hb, heq, Int.add_right_neg]
  · exact absurd rfl hs

private theorem bi_add_opp_sign_gt_eq (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hgt : zb'.natAbs < za.natAbs) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then ((za.natAbs - zb'.natAbs : Nat) : Int)
      else -((za.natAbs - zb'.natAbs : Nat) : Int)) = za + zb' := by
  have hle := Nat.le_of_lt hgt
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · exact absurd rfl hs
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    rw [Int.ofNat_sub hle, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm,
      ← int_eq_neg_natAbs ha, Int.natAbs_of_nonneg (Int.not_lt.mp hb)]
  · rw [Int.ofNat_sub hle, Int.sub_eq_add_neg, Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      ← int_eq_neg_natAbs hb]
  · exact absurd rfl hs

private theorem bi_mul_sign_mag {za zb : Int} (ha0 : za ≠ 0) (hb0 : zb ≠ 0) :
    let rneg := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (rneg = 0#64 ∨ rneg = 1#64) ∧ rneg = (if za * zb < 0 then 1#64 else 0#64) ∧
    (if rneg = 0#64 then ((za.natAbs * zb.natAbs : Nat) : Int)
     else -((za.natAbs * zb.natAbs : Nat) : Int)) = za * zb := by
  dsimp only; rw [Int.natCast_mul]
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · have hpos : 0 < za * zb := by
      have :=
        Int.mul_pos (Int.neg_pos_of_neg ha) (Int.neg_pos_of_neg hb); rwa [Int.neg_mul_neg] at this
    simp only [Int.not_lt.mpr (Int.le_of_lt hpos), ↓reduceIte, show (1#64 ^^^ 1#64) = 0#64 from rfl,
      int_natAbs_eq_neg ha, int_natAbs_eq_neg hb, Int.neg_mul_neg]; exact ⟨Or.inl trivial, trivial,
        trivial⟩
  · have hneg : za * zb < 0 := by
      have := Int.mul_pos (Int.neg_pos_of_neg ha) (int_lt_of_le_ne (Int.not_lt.mp hb) hb0.symm)
      rw [Int.neg_mul] at this; exact Int.neg_neg (za * zb) ▸ Int.neg_lt_neg this
    simp only [hneg, ↓reduceIte, show (1#64 ^^^ 0#64) = 1#64 from rfl,
      show (1#64 = 0#64) = False from d_true rfl, int_natAbs_eq_neg ha,
      Int.natAbs_of_nonneg (Int.not_lt.mp hb), Int.neg_mul, Int.neg_neg]; exact ⟨Or.inr trivial,
        trivial, trivial⟩
  · have hneg : za * zb < 0 := by
      have := Int.mul_pos (int_lt_of_le_ne (Int.not_lt.mp ha) ha0.symm) (Int.neg_pos_of_neg hb)
      rw [Int.mul_neg] at this; exact Int.neg_neg (za * zb) ▸ Int.neg_lt_neg this
    simp only [hneg, ↓reduceIte, show (0#64 ^^^ 1#64) = 1#64 from rfl,
      show (1#64 = 0#64) = False from d_true rfl, Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      int_natAbs_eq_neg hb, Int.mul_neg, Int.neg_neg]; exact ⟨Or.inr trivial, trivial, trivial⟩
  · have hpos := Int.mul_pos (int_lt_of_le_ne (Int.not_lt.mp ha) ha0.symm)
      (int_lt_of_le_ne (Int.not_lt.mp hb) hb0.symm)
    simp only [Int.not_lt.mpr (Int.le_of_lt hpos), ↓reduceIte, show (0#64 ^^^ 0#64) = 0#64 from rfl,
      Int.natAbs_of_nonneg (Int.not_lt.mp ha), Int.natAbs_of_nonneg (Int.not_lt.mp hb)]
    exact ⟨Or.inl trivial, trivial, trivial⟩

private theorem bv64_ofNat_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add a b).symm
private theorem ite_signBit_zero_or_one (z : Int) :
    (if z < 0 then 1#64 else 0#64) = 0#64 ∨ (if z < 0 then 1#64 else 0#64) = 1#64 := by
  by_cases h : z < 0 <;> simp [h]
private theorem natAbs_eq_of_signed_ite {neg : BitVec 64} {m : Nat} {z : Int}
    (h : (if neg = 0#64 then (m : Int) else -(m : Int)) = z) : m = z.natAbs := by
  rw [← h]; by_cases h0 : neg = 0#64 <;> simp [h0]

private theorem inline_mag_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {z : Int}
    (hneg : encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64)
    (hmag : (if z < 0 then 0#64 - (encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit)
      else encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit).toNat = z.natAbs) :
    ∀ (J : Cont [i64]),
      (∀ (xs : Tup Val [i64]) (m_1 : Mem 64), m_1 = m ∧ xs.fst.toNat = z.natAbs → J xs m_1) →
      wp Γ Q X
        (.let_ ⟨.cmp .ne i64 .bool rfl, (.var (encodeInline z >>> 63#64), .imm 0, ())⟩ fun p =>
          .jnz (.var p.fst)
            (.let_ ⟨.sub i64, (.imm 0,
              .var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)), ())⟩ fun p =>
              .jump J (.var p.fst, ()))
            (.jump J (.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)), ())))
        m := by
  intro J hJ; sym =>
    fsteps
    · ftactic =>
        have hlt : z < 0 := by
          by_cases h : z < 0
          · exact h
          · rw [hneg] at hc; simp only [h, ↓reduceIte] at hc; exact absurd rfl hc
        exact ⟨rfl, by
          change (0#64 - _).toNat = z.natAbs
          simpa only [hlt, ↓reduceIte] using hmag⟩
    · ftactic =>
        have hnn : ¬ z < 0 := fun h => by
          rw [hneg] at hc; simp only [h, ↓reduceIte] at hc; exact absurd hc (by decide)
        exact ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

private theorem biLimbs_eq_two_of_hi_ne {z : Int} {lo hi : BitVec 64}
    (hhi : hi ≠ 0#64) (hmag : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    ¬ isInlineInt z ∧ biLimbs z = 2 := by
  have hhiPos : 0 < hi.toNat := Nat.pos_of_ne_zero fun h0 => hhi (BitVec.eq_of_toNat_eq h0)
  have hge : 2 ^ 64 ≤ z.natAbs :=
    hmag ▸ Nat.le_trans (Nat.mul_one (2 ^ 64) ▸ Nat.mul_le_mul_left (2 ^ 64) hhiPos)
      (Nat.le_add_left _ _)
  have hlt : z.natAbs < 2 ^ 128 := by
    have h3 :=
      Nat.add_lt_add_of_lt_of_le lo.isLt (Nat.mul_le_mul_left (2 ^ 64)
        (Nat.le_sub_one_of_lt hi.isLt))
    rwa [hmag, Nat.add_comm (2 ^ 64),
      show 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 from d_true rfl] at h3
  have hnz : z.natAbs ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) hge)
  constructor
  · intro hinl; exact Nat.not_lt_of_ge hge (by
      by_cases h0 : 0 ≤ z
      · have h1 : (z.natAbs : Int) < ((2 ^ 62 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg h0]; exact hinl.2
        exact Nat.lt_trans (Int.ofNat_lt.mp h1) (d_true rfl)
      · have h1 : -((2 ^ 62 : Nat) : Int) ≤ -(z.natAbs : Int) := by
          rw [← int_eq_neg_natAbs (Int.not_le.mp h0)]; exact hinl.1
        exact Nat.lt_of_le_of_lt (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp h1)) (d_true rfl))
  · unfold biLimbs limbLenNat; simp only [hnz, ↓reduceIte]
    have hdiv1 : 1 ≤ z.natAbs.log2 / 64 := by
      have := Nat.div_le_div_right (c :=
        64) ((Nat.le_log2 hnz).mpr hge); rwa [show 64 / 64 = 1 from rfl] at this
    exact congrArg (· + 1) (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
      ((Nat.log2_lt hnz).mpr hlt))) hdiv1)

private theorem bipool_at_repack {pool : BitVec 64} {st : PoolState}
    {scr' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : scr'.length = st.scratch.length)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr scr' ⋆ R) m) :
    (BiPool.At pool { st with scratch := scr' } ⋆ R) m := by
  have hL : BiPool.LimbsAt pool { st with scratch := scr' } = BiPool.LimbsAt pool st := by
    unfold BiPool.LimbsAt; dsimp only; rw [hlen]
  unfold BiPool.At; rw [hL]; fperm hm

private theorem wp_unpack2_scratch4 {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    {pool a b pB : BitVec 64} {st : PoolState} {za zb : Int} {k3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hscr : biLimbs za + biLimbs zb + k3 ≤ st.scratch.length)
    (hpB : pB = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : ∀ aBuf bBuf s3 s4 m3,
      aBuf.length = biLimbs za → bBuf.length = biLimbs zb → s3.length = k3 →
      biLimbs za + biLimbs zb + k3 + s4.length = st.scratch.length →
      limbsVal (aBuf.take (biLimbs za)) = za.natAbs →
      limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs →
      st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 =
        st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za) →
      st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za) + BitVec.ofNat 64 (biLimbs zb) * 8 =
        st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb)) →
      (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb + k3))) s4 ⋆
        R) m3 →
      wp Γ Q X (k (BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0), ())
        (BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0), ())) m3) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
        (Arg.var pool, Arg.var a, Arg.var st.scratchPtr, ()) fun hdrA =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
        (Arg.var pool, Arg.var b, Arg.var pB, ()) fun hdrB =>
       k hdrA hdrB) m := by
  subst hpB; let na := biLimbs za; let nb := biLimbs zb
  unfold BiPool.At BiPool.LimbsAt at hm
  have hsp4 := array64_split4 st.scratchPtr st.scratch na nb k3 hscr
  let s1 := st.scratch.take na; let s2 := (st.scratch.drop na).take nb
  let s3 := (st.scratch.drop (na + nb)).take k3; let s4 := st.scratch.drop (na + nb + k3)
  have hnaNbLe : na + nb ≤ st.scratch.length := Nat.le_trans (Nat.le_add_right _ k3) hscr
  have hs1L : s1.length = na :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right na nb) hnaNbLe)
  have hs2L : s2.length = nb := by
    simp only [s2, List.length_take, List.length_drop, Nat.min_eq_left (le_sub_of_add_le_l hnaNbLe)]
  have hs3L : s3.length = k3 := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (le_sub_of_add_le_l hscr)]
  have hs4L : na + nb + k3 + s4.length = st.scratch.length := by
    simp only [s4, List.length_drop]; exact Nat.add_sub_of_le hscr
  have hpb : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 =
      st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za) :=
    bv64_ptr_mul8 st.scratchPtr (opLim_lt58 hnaLim)
  have hpo := bv64_ptr_add_mul8 st.scratchPtr (opLim_lt58 hnaLim) (opLim_lt58 hnbLim)
  let poolMeta :=
    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length)
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, s1, poolMeta ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + k3))) s4 ⋆ R,
    hwf, hda, Nat.le_of_eq hs1L.symm, by rw [hsp4] at hm; dsimp only [poolMeta]; fperm hm,
    fun aBuf m2 haL haV _ hm2 => ?_⟩
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zb, s2, poolMeta ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + k3))) s4 ⋆ R,
    hwf, hdb, Nat.le_of_eq hs2L.symm, by rw [hpb]; fperm hm2,
    fun bBuf m3 hbL hbV _ hm3 => ?_⟩
  rw [hpb] at hm3
  exact hk aBuf bBuf s3 s4 m3 (haL.trans hs1L) (hbL.trans hs2L) hs3L hs4L haV hbV hpb hpo
    (by unfold BiPool.LimbsAt; dsimp only [poolMeta] at hm3; fperm hm3)

private theorem wp_pack_join4 {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {neg : BitVec 64}
    {aBuf bBuf outBuf rest : List (BitVec 64)} {k1 k2 k3 tn lenBound : Nat}
    {z : Int} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (haLen : aBuf.length = k1) (hbLen : bBuf.length = k2) (hoLen : outBuf.length = k3)
    (hscrLen : k1 + k2 + k3 + rest.length = st.scratch.length)
    (htnLe : tn ≤ k3) (htnLt : tn < 2 ^ 64)
    (hval : limbsVal (outBuf.take tn) = z.natAbs)
    (hzSign : (if neg = 0#64 then (z.natAbs : Int) else -(z.natAbs : Int)) = z)
    (hmax : biLimbs z < biMaxLimbs)
    (hfree : biLimbs z + 1 ≤ st.freeLimbs)
    (hbound : biLimbs z + 1 ≤ lenBound)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))) outBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lenBound →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
      (Arg.var pool, Arg.var neg,
       Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2))),
       Arg.var (BitVec.ofNat 64 tn), PUnit.unit)
      (fun r => .ret (Arg.var r.1, PUnit.unit))) m := by
  have htnBv : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt]
  have hvEq : limbsVal (outBuf.take (BitVec.ofNat 64 tn).toNat) = z.natAbs := by
    rw [htnBv]; exact hval
  refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, outBuf,
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * k1)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) rest ⋆ R,
    hwf, hneg, by rw [htnBv, hoLen]; exact htnLe,
    by rw [hvEq, hzSign]; exact hmax, by rw [hvEq, hzSign]; exact hfree, by fperm hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
  rw [hvEq, hzSign] at hlen' hden'
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = aBuf ++ bBuf ++ outBuf ++ rest := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, haLen, hbLen, hoLen]; exact hscrLen
  have hwf'' : PoolState.Wf { st' with scratch := scr' } :=
    ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hscr'Len]; exact hwf.2.2⟩
  have hExt'' : st.Extends { st' with scratch := scr' } :=
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'Len, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
  have hden'' : BigInt.Denotes { st' with scratch := scr' } res z :=
    BigInt.Denotes.mono (st := st') (st' := { st' with scratch := scr' })
      ⟨rfl, rfl, rfl, by dsimp only; rw [hscr'Len, hscrEq], Nat.le_refl _, rfl⟩ hden'
  dsimp only [wp]
  refine hQ res { st' with scratch := scr' } m' hwf'' hExt''
    (Nat.le_trans hlen' (Nat.add_assoc st.len (biLimbs z) 1 ▸ Nat.add_le_add_left hbound st.len))
    hne' hden'' ?_
  have hjn := array64_join4 st.scratchPtr aBuf bBuf outBuf rest k1 k2 k3 haLen hbLen hoLen
  have hm'' : (BiPool.LimbsAt pool st' ⋆ array64 st'.scratchPtr scr' ⋆ R) m' := by
    rw [hExt.2.1, hscr'Def, ← hjn]; fperm hm'
  exact bipool_at_repack (hscr'Len.trans hExt.2.2.2.1.symm) hm''

private theorem bi_mul_inline_2limb_denotes {st : PoolState} {rneg lo hi : BitVec 64} {z : Int}
    (hwf : st.Wf) (hfree : 3 ≤ st.limbs.length - st.len)
    (hrBit : rneg = 0#64 ∨ rneg = 1#64)
    (hrSgn : rneg = if z < 0 then 1#64 else 0#64)
    (hhiNe : hi ≠ 0#64)
    (hmulEq : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
    let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
    let res := (BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)
    st'.Wf ∧ st.Extends st' ∧ res ≠ 0#64 ∧ BigInt.Denotes st' res z := by
  have hlen3 := add_le_of_le_sub hfree hwf.1
  have hlt2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen3
  have hlt1 := Nat.lt_trans (Nat.lt_succ_self _) hlt2
  have hlt0 := Nat.lt_trans (Nat.lt_succ_self _) hlt1
  dsimp only
  let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
  let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
  have hlimbs'Len : limbs'.length = st.limbs.length := by simp only [limbs', List.length_set]
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (Nat.lt_of_le_of_lt hwf.1 hwf.2.1)
  have ⟨hni, hlim2⟩ := biLimbs_eq_two_of_hi_ne hhiNe hmulEq
  have hg : limbs'[st.len]'(hlimbs'Len ▸ hlt0) = 4#64 ||| rneg := by
    simp only [limbs'];
    rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (d_true rfl))),
      List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self st.len)), List.getElem_set_self]
  have hg1 : limbs'[st.len + 1]'(hlimbs'Len ▸ hlt1) = lo := by
    simp only [limbs']; rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
      List.getElem_set_self]
  have hg2 : limbs'[st.len + 2]'(hlimbs'Len ▸ hlt2) = hi :=
    by simp only [limbs', List.getElem_set_self]
  have hsl : (limbs'.drop (st.len + 1)).take 2 = [lo, hi] := by
    rw [List.drop_eq_getElem_cons (hlimbs'Len ▸ hlt1), List.take_succ_cons,
      List.drop_eq_getElem_cons (hlimbs'Len ▸ hlt2), List.take_succ_cons, List.take_zero, hg1, hg2]
  refine ⟨⟨hlimbs'Len ▸ hlen3, hlimbs'Len ▸ hwf.2.1, hwf.2.2⟩,
    ⟨rfl, rfl, hlimbs'Len, rfl, Nat.le_add_right st.len 3, by
      dsimp only [st', limbs']; rw [pool_set_extends_take (Nat.le_add_right st.len 2),
        pool_set_extends_take (Nat.le_succ st.len), pool_set_extends_take (Nat.le_refl st.len)]⟩,
    hresNe, Or.inr ⟨hni, hresNe, hresEv,
      by dsimp only [st']; rw [hresIdx, hlim2]; exact Nat.le_refl _,
      by rw [hlim2]; exact d_true rfl, by rw [hlim2]; exact d_true rfl,
      by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩⟩
  · dsimp only [st']; rw [hresIdx, hlim2, C0Grind.list_getD_eq_getElem (hlimbs'Len ▸ hlt0), hg,
      show (4#64 ||| rneg) = BitVec.ofNat 64 (4 + rneg.toNat) from
        hrBit.elim (· ▸ d_true rfl) (· ▸ d_true rfl), hrSgn]
    by_cases h : z < 0 <;> simp only [h, ↓reduceIte] <;> exact d_true rfl
  · dsimp only [st']; rw [hresIdx, hlim2, hsl, limbsVal, limbsVal, limbsVal, Nat.mul_zero,
      Nat.add_zero]
    exact hmulEq
  · dsimp only [st']; rw [hresIdx, hlim2, C0Grind.list_getD_eq_getElem (hlimbs'Len ▸ hlt2),
      hg2]; exact hhiNe

private theorem cmpResult64_cases_am {a b : Nat} :
    (cmpResult64 a b = 0#64 → a = b) ∧
    (BitVec.slt 0#64 (cmpResult64 a b) = true → b < a) ∧
    (cmpResult64 a b ≠ 0#64 → ¬ BitVec.slt 0#64 (cmpResult64 a b) = true → a < b) := by
  unfold cmpResult64; by_cases h1 : a < b
  · rw [ite_eq_left h1]; exact ⟨fun h => absurd h (d_true rfl), fun h =>
      absurd h (d_true rfl), fun _ _ => h1⟩
  · rw [ite_eq_right h1]; by_cases h2 : b < a
    · rw [ite_eq_left h2]; exact ⟨fun h => absurd h (d_true rfl), fun _ => h2, fun _ hle =>
        absurd (d_true rfl) hle⟩
    · rw [ite_eq_right h2]
      exact ⟨fun _ => Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1),
        fun h => absurd h (d_true rfl), fun hne _ => absurd rfl hne⟩

private c0_subexpr! bi_add_core_general_sub from bi_add_core_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! bi_add_core_after_unpack_sub from bi_add_core_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_call "bi_unpack_mag", callSkip 2]

private c0_subexpr! bi_add_core_opp_sub from bi_add_core_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_call "bi_unpack_mag", callSkip 2, to_jnz, jnzF]

private theorem bi_add_core_opp_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb zb' resZ : Int} {maxn : Nat}
    {aneg bneg : BitVec 64}
    {aBuf bBuf s3 s4 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hmaxLim : maxn ≤ biOpLimbLimit)
    (hnaMaxLe : biLimbs za ≤ maxn) (hnbMaxLe : biLimbs zb ≤ maxn)
    (hfree : maxn + 2 ≤ st.limbs.length - st.len)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hs3Len : s3.length = maxn + 1)
    (hs4Len : biLimbs za + biLimbs zb + (maxn + 1) + s4.length = st.scratch.length)
    (haVal : limbsVal (aBuf.take (biLimbs za)) = za.natAbs)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hzb'Abs : zb'.natAbs = zb.natAbs)
    (hresZEq : resZ = za + zb')
    (hresLimbs : biLimbs resZ ≤ maxn + 1)
    (hresMax : biLimbs resZ < biMaxLimbs)
    (hanegDef : aneg = if za < 0 then 1#64 else 0#64)
    (hbnegDef : bneg = if zb' < 0 then 1#64 else 0#64)
    (hdiff : aneg ≠ bneg)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64
          (8 * (biLimbs za + biLimbs zb + (maxn + 1)))) s4 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + maxn + 2 →
      res ≠ 0#64 → BigInt.Denotes st' res resZ →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 (8 * na)
    let pO := st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))
    wp Γ Q X (bi_add_core_opp_sub pool (BitVec.ofNat 64 na) (BitVec.ofNat 64 nb)
      st.scratchPtr pB pO aneg bneg) m3 := by
  dsimp only [bi_add_core_opp_sub]
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := opLim_toNat hnaLim
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := opLim_toNat hnbLim
  have hmaxLt64 : maxn + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_succ hmaxLim) (d_true rfl)
  have hresFree : biLimbs resZ + 1 ≤ st.freeLimbs :=
    Nat.le_trans (Nat.succ_le_succ hresLimbs) hfree
  have hzaNegBit : aneg = 0#64 ∨ aneg = 1#64 := by rw [hanegDef]; exact ite_signBit_zero_or_one za
  have hzb'NegBit : bneg = 0#64 ∨ bneg = 1#64 := by rw [hbnegDef]; exact ite_signBit_zero_or_one zb'
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨aBuf, bBuf,
    BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
    by rw [hnaToNat, haLen]; exact Nat.le_refl _,
    by rw [hnbToNat, hbLen]; exact Nat.le_refl _, by fperm hm3, ?_⟩
  rw [hnaToNat, hnbToNat, haVal, hbVal]
  sym =>
    fsteps
    · ftactic =>
        have hres0 : resZ = 0 := by
          rw [hresZEq]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_eq_zero za zb' hdiff
            (cmpResult64_cases_am.1 hc |>.trans hzb'Abs.symm)
        obtain ⟨scr', hscr'Def⟩ : ∃ l, l = aBuf ++ bBuf ++ s3 ++ s4 := ⟨_, rfl⟩
        have hscr'Len : scr'.length = st.scratch.length := by
          rw [hscr'Def]; simp only [List.length_append, haLen, hbLen, hs3Len]; exact hs4Len
        refine hQ 1#64 { st with scratch := scr' } m3 ⟨hwf1, hwf2, hscr'Len.symm ▸ hwf3⟩
          ⟨rfl, rfl, rfl, hscr'Len, Nat.le_refl _, rfl⟩
          (Nat.le_trans (Nat.le_add_right st.len maxn) (Nat.le_add_right _ 2)) (d_true rfl)
          (by rw [hres0]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) ?_
        have hjn := array64_join4 st.scratchPtr aBuf bBuf s3 s4 na nb (maxn + 1) haLen hbLen hs3Len
        exact bipool_at_repack hscr'Len (by rw [hscr'Def, ← hjn]; fperm hm3)
    · ftactic =>
        have hgt := cmpResult64_cases_am.2.1 hc
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨aBuf, bBuf, s3, BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnaToNat, haLen]; exact Nat.le_refl _,
          by rw [hnbToNat, hbLen]; exact Nat.le_refl _,
          by rw [hnaToNat, hs3Len]; exact Nat.le_trans hnaMaxLe (Nat.le_succ _),
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact Nat.le_of_lt hgt, by fperm hm3, ?_⟩
        dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4; clear hm3
        rw [hnaToNat, hnbToNat, haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if aneg = 0#64 then ((za.natAbs - zb.natAbs : Nat) : Int)
            else -((za.natAbs - zb.natAbs : Nat) : Int)) = resZ := by
          rw [hanegDef, hresZEq, ← hzb'Abs]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_gt_eq za zb' hdiff (hzb'Abs.symm ▸ hgt)
        have habsEq := natAbs_eq_of_signed_ite hdiffEq
        rw [habsEq] at htnLe houtVal hdiffEq ⊢; rw [hs3Len] at htnLe
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzaNegBit haLen hbLen (houtLen.trans hs3Len) hs4Len htnLe
          (Nat.lt_of_le_of_lt htnLe hmaxLt64) houtVal hdiffEq hresMax hresFree
          (Nat.succ_le_succ hresLimbs) (by fperm hm4)
          (fun res st' m' hwf' hExt hlen' =>
            hQ res st' m' hwf' hExt (Nat.add_assoc st.len maxn 2 ▸ hlen'))
    · ftactic =>
        have hlt := cmpResult64_cases_am.2.2 (by assumption)
          (by simp only [hc, Bool.false_eq_true, not_false_eq_true])
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨bBuf, aBuf, s3, BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnbToNat, hbLen]; exact Nat.le_refl _,
          by rw [hnaToNat, haLen]; exact Nat.le_refl _,
          by rw [hnbToNat, hs3Len]; exact Nat.le_trans hnbMaxLe (Nat.le_succ _),
          by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact Nat.le_of_lt hlt, by fperm hm3, ?_⟩
        dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4; clear hm3
        rw [hnaToNat, hnbToNat, haVal, hbVal] at htnLe houtVal ⊢
        have hdiffEq : (if bneg = 0#64 then ((zb.natAbs - za.natAbs : Nat) : Int)
            else -((zb.natAbs - za.natAbs : Nat) : Int)) = resZ := by
          rw [hbnegDef, hresZEq, ← hzb'Abs, Int.add_comm]; rw [hanegDef, hbnegDef] at hdiff
          exact bi_add_opp_sign_gt_eq zb' za (fun h => hdiff h.symm) (hzb'Abs.symm ▸ hlt)
        have habsEq := natAbs_eq_of_signed_ite hdiffEq
        rw [habsEq] at htnLe houtVal hdiffEq ⊢; rw [hs3Len] at htnLe
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf hzb'NegBit haLen hbLen (houtLen.trans hs3Len) hs4Len htnLe
          (Nat.lt_of_le_of_lt htnLe hmaxLt64) houtVal hdiffEq hresMax hresFree
          (Nat.succ_le_succ hresLimbs) (by fperm hm4)
          (fun res st' m' hwf' hExt hlen' =>
            hQ res st' m' hwf' hExt (Nat.add_assoc st.len maxn 2 ▸ hlen'))

private theorem bi_add_core_after_unpack_wp {Γ : Env}
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool flipB : BitVec 64} {st : PoolState} {za zb : Int}
    {aBuf bBuf s3 s4 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hflip : flipB = 0#64 ∨ flipB = 1#64)
    (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : max (biLimbs za) (biLimbs zb) + 2 ≤ st.limbs.length - st.len)
    (haBufLen : aBuf.length = biLimbs za) (hbBufLen : bBuf.length = biLimbs zb)
    (hs3Len : s3.length = max (biLimbs za) (biLimbs zb) + 1)
    (hs4Len : biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1) + s4.length =
      st.scratch.length)
    (haBufVal : limbsVal (aBuf.take (biLimbs za)) = za.natAbs)
    (hbBufVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * biLimbs za)) bBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (biLimbs za + biLimbs zb))) s3 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64
        (8 * (biLimbs za + biLimbs zb + (max (biLimbs za) (biLimbs zb) + 1)))) s4 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 2 →
      res ≠ 0#64 →
      BigInt.Denotes st' res (if flipB = 0#64 then za + zb else za - zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 na * 8
    let pO := pB + BitVec.ofNat 64 nb * 8
    let hdrA := BitVec.ofNat 64 (2 * na + if za < 0 then 1 else 0)
    let hdrB := BitVec.ofNat 64 (2 * nb + if zb < 0 then 1 else 0)
    wp Γ Q X (bi_add_core_after_unpack_sub pool flipB
      (BitVec.ofNat 64 na) (BitVec.ofNat 64 nb) st.scratchPtr pB pO hdrA hdrB) m3 := by
  dsimp only [bi_add_core_after_unpack_sub]
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hmaxLim : maxn ≤ biOpLimbLimit := Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := opLim_toNat hnaLim
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := opLim_toNat hnbLim
  have hpb : st.scratchPtr + BitVec.ofNat 64 na * 8 = st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
    bv64_ptr_mul8 st.scratchPtr (opLim_lt58 hnaLim)
  have hpo : st.scratchPtr + BitVec.ofNat 64 (8 * na) + BitVec.ofNat 64 nb * 8 =
      st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
    bv64_ptr_add_mul8 st.scratchPtr (opLim_lt58 hnaLim) (opLim_lt58 hnbLim)
  let zb' : Int := if flipB = 0#64 then zb else -zb
  have hzb'Abs : zb'.natAbs = zb.natAbs := by
    dsimp only [zb']; by_cases hf : flipB = 0#64 <;> simp [hf]
  have hresZEq' : (if flipB = 0#64 then za + zb else za - zb) = za + zb' := by
    dsimp only [zb']; by_cases hf : flipB = 0#64
    · rw [ite_eq_left hf, ite_eq_left hf]
    · rw [ite_eq_right hf, ite_eq_right hf, Int.sub_eq_add_neg]
  have hresLimbs : biLimbs (if flipB = 0#64 then za + zb else za - zb) ≤ maxn + 1 := by
    rcases hflip with rfl | rfl
    · simpa only [↓reduceIte] using biLimbs_add_le za zb
    · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]; exact biLimbs_sub_le za zb
  have hresMax : biLimbs (if flipB = 0#64 then za + zb else za - zb) < biMaxLimbs :=
    Nat.lt_of_le_of_lt (Nat.le_trans hresLimbs (Nat.succ_le_succ hmaxLim)) (d_true rfl)
  have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
  have hbnegEq : ((BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) &&& 1) ^^^ flipB) =
      if zb' < 0 then 1#64 else 0#64 := by
    rw [bv64_hdr_sign_bit (z := zb) hnbMax]; exact bi_sign_bit_xor hbNe0 hflip
  sym =>
    fsteps
    · ftactic =>
        have hsame := hc; rw [hanegEq, hbnegEq] at hsame
        refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨aBuf, bBuf, s3, BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆ R,
          by rw [hnaToNat, haBufLen]; exact Nat.le_refl _,
          by rw [hnbToNat, hbBufLen]; exact Nat.le_refl _,
          by rw [hnaToNat, hnbToNat, hs3Len]; exact Nat.le_refl _,
          by rw [hnaToNat, hnbToNat]
             exact Nat.lt_of_le_of_lt (Nat.succ_le_succ hmaxLim) (d_true rfl),
          by rw [hpb, hpo]; fperm hm3, ?_⟩
        dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4; clear hm3
        rw [hpb, hpo] at hm4; rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
        have hsumEq : (if (if za < 0 then 1#64 else 0#64) = 0#64 then
            ((za.natAbs + zb.natAbs : Nat) : Int)
            else -((za.natAbs + zb.natAbs : Nat) : Int)) =
              if flipB = 0#64 then za + zb else za - zb := by
          rw [hresZEq', ← hzb'Abs]; exact bi_add_same_sign_eq za zb' hsame
        have habsEq := natAbs_eq_of_signed_ite hsumEq
        rw [habsEq] at htnLe houtVal hsumEq ⊢; rw [hs3Len] at htnLe
        rw [hpb, hpo, hanegEq]
        refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := maxn + 2)
          hPack hwf (ite_signBit_zero_or_one za) haBufLen hbBufLen
            (houtLen.trans hs3Len) hs4Len htnLe
          (Nat.lt_of_le_of_lt (Nat.le_trans htnLe (Nat.succ_le_succ hmaxLim)) (d_true rfl))
          houtVal hsumEq hresMax (Nat.le_trans (Nat.succ_le_succ hresLimbs) hfree)
          (Nat.succ_le_succ hresLimbs) (by fperm hm4)
          (fun res st' m' hwf' hExt hlen' =>
            hQ res st' m' hwf' hExt (Nat.add_assoc st.len maxn 2 ▸ hlen'))
    · ftactic =>
        have hdiff := hc; rw [hanegEq, hbnegEq] at hdiff; rw [hpb, hpo, hanegEq, hbnegEq]
        exact bi_add_core_opp_wp hCmp hSub hPack hwf hnaLim hnbLim hmaxLim (Nat.le_max_left _ _)
          (Nat.le_max_right _ _) hfree haBufLen hbBufLen hs3Len hs4Len haBufVal hbBufVal
          hzb'Abs hresZEq' hresLimbs hresMax rfl rfl hdiff hm3 hQ

private theorem bi_add_core_general_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b flipB : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hflip : flipB = 0#64 ∨ flipB = 1#64)
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : max (biLimbs za) (biLimbs zb) + 2 ≤ st.limbs.length - st.len)
    (hscr : biLimbs za + biLimbs zb + max (biLimbs za) (biLimbs zb) + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 2 →
      res ≠ 0#64 →
      BigInt.Denotes st' res (if flipB = 0#64 then za + zb else za - zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    let maxn := max na nb
    wp Γ Q X (bi_add_core_general_sub pool a b flipB
      (BitVec.ofNat 64 na) (BitVec.ofNat 64 nb) (BitVec.ofNat 64 maxn)) m := by
  dsimp only [bi_add_core_general_sub]
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hmaxLim : maxn ≤ biOpLimbLimit := Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := opLim_toNat hnaLim
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := opLim_toNat hnbLim
  have hmaxToNat : (BitVec.ofNat 64 maxn).toNat = maxn := opLim_toNat hmaxLim
  have hneedToNat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb +
      BitVec.ofNat 64 maxn + 1#64).toNat = na + nb + maxn + 1 := by
    have h12 : na + nb < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hnaLim hnbLim) (d_true rfl)
    have h123 : na + nb + maxn < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hnaLim hnbLim) hmaxLim) (d_true rfl)
    have h1234 : na + nb + maxn + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add hnaLim hnbLim) hmaxLim))
        (d_true rfl)
    simp only [BitVec.toNat_add, hnaToNat, hnbToNat, hmaxToNat, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt h123, Nat.mod_eq_of_lt h1234]
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
    unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
  generalize hRam : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Ram at hmBox
  clear hRam
  sym =>
    fsteps
    tactic =>
      clear hmBox Ram
      refine wp_unpack2_scratch4 (k3 := maxn + 1) hUnpack hwf hda hdb hnaLim hnbLim
        (Nat.add_assoc (na + nb) maxn 1 ▸ hscr) rfl hm
        fun aBuf bBuf s3 s4 m3 haL hbL hs3L hs4L haV hbV _ _ hm3 =>
        bi_add_core_after_unpack_wp hAdd hCmp hSub hPack hwf hflip hbNe0
          hnaLim hnbLim hnaMax hnbMax hfree haL hbL hs3L hs4L haV hbV hm3 hQ

/-! ## 11. `bi_add_core_wp` -/

public section

theorem bi_add_core_wp (Γ : Env)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biAddCoreSpec xs m Q X → Func.wp Γ bi_add_core.body xs m Q X := by
  rintro ⟨pool, a, b, flipB, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hflip, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  let resZ := if flipB = 0#64 then za + zb else za - zb
  have hfree' : maxn + 2 ≤ st.limbs.length - st.len := hfree
  have hnaLim' : na ≤ biOpLimbLimit := hnaLim
  have hnbLim' : nb ≤ biOpLimbLimit := hnbLim
  have hscr' : na + nb + maxn + 1 ≤ st.scratch.length := hscr
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  dsimp only [Func.wp, bi_add_core, bi_add_core_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 := (BigInt.Denotes.eq_one_iff hda).mp hc; have hnbLeMax := Nat.le_max_right na nb
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ; sym =>
          fsteps
          · ftactic =>
              have hresEq : resZ = -zb := by
                simp only [resZ, hflip.resolve_left (by assumption), ha0,
                  show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte, Int.zero_sub]
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st, zb, R, hwf, hdb, Nat.le_trans (Nat.succ_le_succ hnbLeMax)
                (Nat.le_trans (Nat.le_succ _) hfree'), hm,
                  fun res st' m' hwf' hExt hlen' hne' hden' hm' => by
                    have hden'' : BigInt.Denotes st' res resZ := by rwa [hresEq]
                    exact hJ _ _ (hQ res st' m' hwf' hExt (Nat.le_trans hlen' (Nat.le_trans
                      (Nat.succ_le_succ (Nat.add_le_add_left hnbLeMax _)) (Nat.le_succ _)))
                      hne' hden'' hm')⟩
          · ftactic =>
              have hfl0 : flipB = 0#64 := by assumption
              have hresEq : resZ = zb := by simp only [resZ, hfl0, ha0, ↓reduceIte, Int.zero_add]
              have hden'' : BigInt.Denotes st b resZ := by rwa [hresEq]
              exact hQ b st m hwf (PoolState.Extends.refl st)
                (Nat.le_trans (Nat.le_add_right st.len maxn) (Nat.le_add_right _ 2))
                (BigInt.Denotes.ne_zero hdb) hden'' hm
    · ftactic =>
        have hresEq : resZ = za := by
          have hb0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
          rcases hflip with rfl | rfl <;> simp only [resZ, hb0,
            show (1#64 = 0#64) = False from d_true rfl,
            ↓reduceIte, Int.add_zero, Int.sub_zero]
        have hden'' : BigInt.Denotes st a resZ := by rwa [hresEq]
        exact hQ a st m hwf (PoolState.Extends.refl st)
          (Nat.le_trans (Nat.le_add_right st.len maxn) (Nat.le_add_right _ 2))
          (BigInt.Denotes.ne_zero hda) hden'' hm
    · ftactic =>
        have haNe0 := den_ne0 hda (by assumption); have hbNe0 := den_ne0 hdb (by assumption)
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]; refine ⟨st, za, R, hwf, hda, hm,
          ?_⟩
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]; refine ⟨st, zb, R, hwf, hdb, hm,
          ?_⟩
        have hnaMod := Nat.mod_eq_of_lt (opLim_lt64 hnaLim'); have hnbMod :=
          Nat.mod_eq_of_lt (opLim_lt64 hnbLim')
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact absurd (hnaMod ▸ (by
                assumption : biMaxLimbs < na % 2 ^ 64)) (Nat.not_lt_of_ge (Nat.le_of_lt hnaMax))
          · ftactic =>
              exact absurd (hnbMod ▸ (by
                assumption : biMaxLimbs < nb % 2 ^ 64)) (Nat.not_lt_of_ge (Nat.le_of_lt hnbMax))
          · ftactic =>
              refine wp_join_group (ts :=
                [i64]) (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
              · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩; subst hm1; subst hmv; dsimp only [Blocks.get_here]
                exact bi_add_core_general_wp hUnpack hAdd hCmp hSub hPack hwf hflip hda hdb
                  hbNe0 hnaLim' hnbLim' hnaMax hnbMax hfree' hscr' hm hQ
              · intro J hJ; sym =>
                  fsteps
                  · ftactic =>
                      have hgt : nb % 2 ^ 64 < na % 2 ^ 64 := by assumption
                      rw [hnaMod, hnbMod] at hgt
                      exact ⟨rfl,
                        congrArg (BitVec.ofNat 64) (Nat.max_eq_left (Nat.le_of_lt hgt)).symm⟩
                  · ftactic =>
                      have hle : ¬ nb % 2 ^ 64 < na % 2 ^ 64 := by assumption
                      rw [hnaMod, hnbMod] at hle
                      exact ⟨rfl,
                        congrArg (BitVec.ofNat 64) (Nat.max_eq_right (Nat.le_of_not_lt hle)).symm⟩

/-! ## 12–13. `bi_add_wp` & `bi_sub_wp` -/

private noncomputable def biAddSubExpr (c : OpCode [i64, i64] [i64]) (flipImm : Int)
    (xs : Tup Val [i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i64) (Arg.var xs.snd.fst, Arg.var xs.snd.snd.fst, ())) fun p =>
  Expr.let_ (Op.mk (OpCode.and i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var xs.snd.fst, Arg.imm 1, ())) fun p =>
    Expr.let_ (Op.mk (OpCode.and i64)
      (Arg.var xs.snd.fst, Arg.imm 9223372036854775808, ())) fun p_1 =>
    Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p.fst, Arg.var p_1.fst, ())) fun p =>
    Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var xs.snd.snd.fst, Arg.imm 1, ())) fun p_2 =>
    Expr.let_ (Op.mk (OpCode.and i64)
      (Arg.var xs.snd.snd.fst, Arg.imm 9223372036854775808, ())) fun p_3 =>
    Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p_2.fst, Arg.var p_3.fst, ())) fun p_4 =>
    Expr.let_ (Op.mk c (Arg.var p.fst, Arg.var p_4.fst, ())) fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
      (Arg.var xs.fst, Arg.var p.fst, ()) fun p => Expr.ret (Arg.var p.fst, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_add_core"
      (Arg.var xs.fst, Arg.var xs.snd.fst, Arg.var xs.snd.snd.fst, Arg.imm flipImm, ()) fun p =>
      Expr.ret (Arg.var p.fst, ()))

private theorem wp_addsub_binop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (c : OpCode [i64, i64] [i64]) (opBv : BitVec 64 → BitVec 64 → BitVec 64)
    (hc : (c = OpCode.add i64 ∧ opBv = HAdd.hAdd) ∨ (c = OpCode.sub i64 ∧ opBv = HSub.hSub))
    (u1 u2 : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (opBv u1 u2, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk c (Arg.var u1, Arg.var u2, ())) k) m := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · sym => fsteps; exact hk
  · sym => fsteps; exact hk

private theorem bi_addsub_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec)
    (c : OpCode [i64, i64] [i64]) (opBv : BitVec 64 → BitVec 64 → BitVec 64)
    (opInt : Int → Int → Int) (flipImm : Int) (flipB : BitVec 64)
    (hcOp : (c = OpCode.add i64 ∧ opBv = HAdd.hAdd) ∨ (c = OpCode.sub i64 ∧ opBv = HSub.hSub))
    (hInline : ∀ {a b : Int}, isInlineInt a → isInlineInt b →
      (opBv (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = opInt a b)
    (hFlip : (IntCast.intCast flipImm : BitVec 64) = flipB)
    (hCtor : flipB = 0#64 ∨ flipB = 1#64)
    (hMatch : ∀ a b : Int, (if flipB = 0#64 then a + b else a - b) = opInt a b) :
    ∀ (xs : Tup Val [i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        let na := biLimbs za
        let nb := biLimbs zb
        let maxn := max na nb
        st.Wf ∧ BigInt.Denotes st xs.snd.fst za ∧ BigInt.Denotes st xs.snd.snd.fst zb ∧
        na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
        maxn + 2 ≤ st.freeLimbs ∧ na + nb + maxn + 1 ≤ st.scratch.length ∧
        (BiPool.At xs.fst st ⋆ R) m ∧
        ∀ res st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
          res ≠ 0#64 → BigInt.Denotes st' res (opInt za zb) →
          (BiPool.At xs.fst st' ⋆ R) m' → Q (res, ()) m') →
      wp Γ Q X (biAddSubExpr c flipImm xs) m := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let maxn := max (biLimbs za) (biLimbs zb)
  have hfree' : maxn + 2 ≤ st.freeLimbs := hfree
  dsimp only [biAddSubExpr]
  sym =>
    fsteps
    · ftactic =>
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by assumption
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        rcases hda with ⟨_, haEq⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, hbEq⟩ | ⟨hni, _⟩
          · subst haEq; subst hbEq
            have hres : (opBv ((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit))
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt =
                opInt za zb := by
              rw [encodeInline_sx hia, encodeInline_sx hib]; exact hInline hia hib
            apply wp_addsub_binop c opBv hcOp
            refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
            refine ⟨st, R, hwf, Nat.le_trans (Nat.le_add_left 2 maxn) hfree', hm, ?_⟩
            intro res st' m' hwf' hExt hlen' hne' hden' hm'
            have hden'' : BigInt.Denotes st' res (opInt za zb) := by
              change BigInt.Denotes st' res (opBv
                ((encodeInline za >>> 1#64) ||| (encodeInline za &&& biSignBit))
                ((encodeInline zb >>> 1#64) ||| (encodeInline zb &&& biSignBit))).toInt at hden'
              rwa [hres] at hden'
            exact hQ res st' m' hwf' hExt
              (Nat.le_trans hlen' (Nat.add_le_add_right (Nat.le_add_right st.len maxn) 2))
              hne' hden'' hm'
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        refine wp_call_spec hCore ?_; dsimp only [vals, Arg.val]
        rw [show (IntCast.intCast flipImm : BitVec 64) = flipB from hFlip]
        refine ⟨st, za, zb, R, hwf, hCtor, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hlen' hne' hden' hm'
        rw [hMatch] at hden'; exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem bi_add_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biAddSpec xs m Q X → Func.wp Γ bi_add.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, bi_add, bi_add_body]
    exact bi_addsub_wp Γ hFrom hCore (OpCode.add i64) HAdd.hAdd HAdd.hAdd 0 0#64
      (Or.inl ⟨rfl, rfl⟩) (fun ha hb => bv64_ofInt_add_inline ha hb) rfl (Or.inl rfl)
      (fun _ _ => rfl) xs m Q X h

theorem bi_sub_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hCore : Γ.Has "bi_add_core" biAddCoreSpec) :
    ∀ xs m Q X, biSubSpec xs m Q X → Func.wp Γ bi_sub.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, bi_sub, bi_sub_body]
    exact bi_addsub_wp Γ hFrom hCore (OpCode.sub i64) HSub.hSub HSub.hSub 1 1#64
      (Or.inr ⟨rfl, rfl⟩) (fun ha hb => bv64_ofInt_sub_inline ha hb) rfl (Or.inr rfl)
      (fun _ _ => by simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]) xs m Q X h

/-! ## 14. `bi_mul_wp` -/

private c0_subexpr! bi_mul_general_sub from bi_mul_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_load]

private c0_subexpr! bi_mul_inline_sub from bi_mul_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private theorem bi_mul_general_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hfree : biLimbs za + biLimbs zb + 1 ≤ st.freeLimbs)
    (hscr : 2 * (biLimbs za + biLimbs zb) ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + biLimbs za + biLimbs zb + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (za * zb) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za
    let nb := biLimbs zb
    wp Γ Q X (bi_mul_general_sub pool a b (BitVec.ofNat 64 na) (BitVec.ofNat 64 nb)
      (2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb)) (pool + 32#64)) m := by
  dsimp only [bi_mul_general_sub]
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have ⟨hrBit, _, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := opLim_toNat hnaLim
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := opLim_toNat hnbLim
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
    unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
  generalize hRmul : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Rmul at hmBox
  clear hRmul
  sym =>
    fsteps
    tactic =>
      clear hmBox Rmul
      refine wp_unpack2_scratch4 (k3 := na + nb) hUnpack hwf hda hdb hnaLim hnbLim
        (Nat.two_mul (na + nb) ▸ hscr) rfl hm
        fun aBuf bBuf s3 s4 m3 haBufLen hbBufLen hs3Len hs4Len haBufVal hbBufVal hpb hpo hm3L => ?_
      dsimp only [lift2, Arg.val]
      have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
      have hbnegEq := bv64_hdr_sign_bit (z := zb) hnbMax
      have hsumLim : na + nb ≤ biOpLimbLimit + biOpLimbLimit := Nat.add_le_add hnaLim hnbLim
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨aBuf, bBuf, s3,
        BiPool.LimbsAt pool st ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (na + nb)))) s4 ⋆ R,
        by rw [hnaToNat, haBufLen]; exact Nat.le_refl _,
        by rw [hnbToNat, hbBufLen]; exact Nat.le_refl _,
        by rw [hnaToNat, hnbToNat, hs3Len]; exact Nat.le_refl _,
        by rw [hnaToNat, hnbToNat]; exact Nat.lt_of_le_of_lt hsumLim (d_true rfl),
        by rw [hpb, hpo]; fperm hm3L, ?_⟩
      dsimp only [lift2, Arg.val]
      intro outBuf m4 houtLen htnLe houtVal hm4; clear hm3L
      rw [hpb, hpo] at hm4
      rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
      have hprodLimbs : biLimbs (za * zb) ≤ na + nb := biLimbs_mul_le za zb
      have hprodMax : biLimbs (za * zb) < biMaxLimbs :=
        Nat.lt_of_le_of_lt (Nat.le_trans hprodLimbs hsumLim) (d_true rfl)
      have habsMul : za.natAbs * zb.natAbs = (za * zb).natAbs := (Int.natAbs_mul za zb).symm
      rw [habsMul] at htnLe houtVal hrVal ⊢; rw [hs3Len] at htnLe
      rw [hpb, hpo, hanegEq, hbnegEq]
      refine wp_pack_join4 (aBuf := aBuf) (bBuf := bBuf) (lenBound := na + nb + 1)
        hPack hwf hrBit haBufLen hbBufLen (houtLen.trans hs3Len) hs4Len htnLe
        (Nat.lt_of_le_of_lt (Nat.le_trans htnLe hsumLim) (d_true rfl))
        houtVal hrVal hprodMax (Nat.le_trans (Nat.succ_le_succ hprodLimbs) hfree)
        (Nat.succ_le_succ hprodLimbs) (by fperm hm4)
        (fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
          hQ res st' m' hwf' hExt
            (by rwa [← Nat.add_assoc st.len (na + nb) 1, ← Nat.add_assoc st.len na nb] at hlen')
            hne' hden' hm')

private theorem bi_mul_inline_wp {Γ : Env}
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    {pool aNeg bNeg amag bmag : Val i64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : 3 ≤ st.limbs.length - st.len)
    (haneg : aNeg = if za < 0 then 1#64 else 0#64)
    (hbneg : bNeg = if zb < 0 then 1#64 else 0#64)
    (hamagEq : amag.toNat = za.natAbs) (hbmagEq : bmag.toNat = zb.natAbs)
    (hum : (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat +
      2 ^ 64 * (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = za.natAbs * zb.natAbs)
    (hrBit : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64 ∨
      ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 1#64)
    (hrSgn : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) =
      if za * zb < 0 then 1#64 else 0#64)
    (hrVal : (if ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64
      then (↑(za.natAbs * zb.natAbs) : Int) else -↑(za.natAbs * zb.natAbs)) = za * zb)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + 3 →
      res ≠ 0#64 → BigInt.Denotes st' res (za * zb) → (BiPool.At pool st' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (bi_mul_inline_sub pool aNeg amag bNeg bmag) m := by
  dsimp only [bi_mul_inline_sub]
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hrnegEq : aNeg ^^^ bNeg =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by rw [haneg, hbneg]
  sym =>
    fsteps
    · ftactic =>
        let lo := amag * bmag
        have hloEq : lo.toNat = za.natAbs * zb.natAbs := by
          have hloBv : lo.toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
            simp only [lo, BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
          have hhi0 : (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = 0 := by
            rw [Nat.shiftRight_eq_div_pow, ← hamagEq, ← hbmagEq, hc]; rfl
          rw [hhi0, Nat.mul_zero, Nat.add_zero] at hum; rw [hloBv]; exact hum
        refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val, lift2]; unfold BiPool.At at hm
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf,
          by change (aNeg ^^^ bNeg) = 0#64 ∨ (aNeg ^^^ bNeg) = 1#64
             rw [hrnegEq]; exact hrBit,
          Nat.le_trans (d_true rfl) hfree, by fperm hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
        have hzEq : (if (aNeg ^^^ bNeg) = 0#64 then (lo.toNat : Int) else -(lo.toNat : Int)) =
            za * zb := by rw [hrnegEq, hloEq]; exact hrVal
        have hden'' : BigInt.Denotes st' res (za * zb) := by
          change BigInt.Denotes st' res
            (if (aNeg ^^^ bNeg) = 0#64 then (lo.toNat : Int) else -(lo.toNat : Int)) at hden'
          rwa [hzEq] at hden'
        refine hQ res st' m' hwf' hExt (Nat.le_trans hlen' (Nat.le_succ _)) hne' hden'' ?_
        unfold BiPool.At; rw [hExt.2.1, hscrEq]; fperm hm'
    · ftactic =>
        have hhiNe : BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64) ≠ 0#64 := hc
        unfold BiPool.At BiPool.LimbsAt at hm
        have hm0 : (cell64 pool st.limbsPtr ⋆
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by fperm hm
        clear hm
        generalize hRmi : (cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rmi at hm0
        sym =>
          fsteps
          ftactic =>
            rename_i m1 pk0 hpk0 _ _ m2 pk1 hpk1 _ _ m3 pk2 hpk2 _ _ m4 hm4
            have hpk2Len : pk2.length = st.limbs.length := by
              rw [hpk2, hpk1, hpk0]; simp only [List.length_set]
            have hmulEq : (amag * bmag).toNat +
                2 ^ 64 * (BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64)).toNat =
                (za * zb).natAbs := by
              rw [Int.natAbs_mul]
              have h1 : (amag * bmag).toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
              have h2 : BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64) =
                  BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64) := by
                simp only [hamagEq, hbmagEq, Nat.shiftRight_eq_div_pow]
              rw [h1, h2]; exact hum
            have ⟨hwf', hExt, hresNe, hden'⟩ := bi_mul_inline_2limb_denotes
              (rneg := aNeg ^^^ bNeg) hwf hfree
              (by rw [hrnegEq]; exact hrBit) (by rw [hrnegEq]; exact hrSgn) hhiNe hmulEq
            rw [← hpk0, ← hpk1, ← hpk2] at hwf' hExt hden'
            have hlenBv := bv64_ofNat_add_nat st.len 3
            refine hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
              { st with len := st.len + 3, limbs := pk2 } m4 hwf' hExt
              (Nat.le_refl _) hresNe hden' ?_
            rw [← hRmi, hlenBv] at hm4
            unfold BiPool.At BiPool.LimbsAt; dsimp only; rw [hpk2Len]; fperm hm4

theorem bi_mul_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biMulSpec xs m Q X → Func.wp Γ bi_mul.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb
  have hfree' : na + nb + 1 ≤ st.limbs.length - st.len := hfree
  have hnaLim' : na ≤ biOpLimbLimit := hnaLim
  have hnbLim' : nb ≤ biOpLimbLimit := hnbLim
  have hscr' : 2 * (na + nb) ≤ st.scratch.length := hscr
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have hlenLe0 : st.len ≤ st.len + na + nb + 1 :=
    Nat.le_trans (Nat.le_add_right st.len na)
      (Nat.le_trans (Nat.le_add_right _ nb) (Nat.le_succ _))
  dsimp only [Func.wp, bi_mul, bi_mul_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) hlenLe0 (d_true rfl)
          (by rw [ha0, Int.zero_mul]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
    · ftactic =>
        have hb0 := (BigInt.Denotes.eq_one_iff hdb).mp (by assumption)
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) hlenLe0 (d_true rfl)
          (by rw [hb0, Int.mul_zero]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
    · ftactic =>
        have haNe0 := den_ne0 hda (by assumption); have hbNe0 := den_ne0 hdb (by assumption)
        have ⟨hrBit, hrSgn, hrVal⟩ := bi_mul_sign_mag haNe0 hbNe0
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb (by assumption)
        have hna1 : na = 1 :=
          by change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 :=
          by change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1, hamagEq⟩; subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts :=
                [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2, hbmagEq⟩; subst m2; dsimp only [Blocks.get_here]
                have hum := umul128_nat amag bmag; dsimp only at hum; rw [hamagEq, hbmagEq] at hum
                exact bi_mul_inline_wp hMag1 hwf (by rw [hna1, hnb1] at hfree'; exact hfree')
                  haneg hbneg hamagEq hbmagEq hum hrBit hrSgn hrVal hm
                  (fun res st' m' hwf' hExt hlen' => hQ res st' m' hwf' hExt (by
                    change st'.len ≤ st.len + na + nb + 1
                    rw [hna1, hnb1, Nat.add_assoc st.len 1 1,
                      Nat.add_assoc st.len 2 1]; exact hlen'))
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 := den_ne0 hda (by assumption); have hbNe0 := den_ne0 hdb (by assumption)
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]; refine ⟨st, za, R, hwf, hda, hm,
          ?_⟩
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]; refine ⟨st, zb, R, hwf, hdb, hm,
          ?_⟩
        sym =>
          fsteps
          · ftactic => exact absurd (Nat.mod_eq_of_lt (opLim_lt64 hnaLim') ▸
              (by assumption : biMaxLimbs < na % 2 ^ 64)) (Nat.not_lt_of_ge (Nat.le_of_lt hnaMax))
          · ftactic => exact absurd (Nat.mod_eq_of_lt (opLim_lt64 hnbLim') ▸
              (by assumption : biMaxLimbs < nb % 2 ^ 64)) (Nat.not_lt_of_ge (Nat.le_of_lt hnbMax))
          · ftactic =>
              exact bi_mul_general_wp hUnpack hMul hPack hwf hda hdb haNe0 hbNe0
                hnaLim' hnbLim' hnaMax hnbMax hfree hscr' hm hQ

end

end LeanQbe.T.Std.BigNum.Proofs
