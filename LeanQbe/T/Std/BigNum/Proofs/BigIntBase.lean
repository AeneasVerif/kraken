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
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proofs for Base `BigInt` Operations (`Proofs/BigIntBase.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for the 10 foundational
`BigInt` functions:
`bi_pool_init`, `bi_is_neg`, `bi_limb_len`, `bi_unpack_mag`, `bi_from_mag1`, `bi_pack_limbs`,
`bi_from_i64`, `bi_cmp_pool_mag`, `bi_cmp`, `bi_neg`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## Shared BitVec / Pool Helper Lemmas -/

public section

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt58_lt64 {k : Nat} (hk : k < 2 ^ 58) : k < 2 ^ 64 := Nat.lt_trans hk (d_true rfl)
private theorem maxLimbs_lt58 {n : Nat} (h : n < biMaxLimbs) : n < 2 ^ 58 :=
  Nat.lt_trans h (d_true rfl)
private theorem bv64_toNat_ofNat {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
private theorem mul8_lt64 {k : Nat} (hk : k < 2 ^ 58) : 8 * k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (d_true rfl)) (d_true rfl)
private theorem mul2_add1_lt64 {n : Nat} (hn : n < 2 ^ 58) : 2 * n + 1 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn (d_true rfl)) 1)
    (d_true rfl)
private theorem bv64_mul8_div8 {k : Nat} (hk : k < 2 ^ 58) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k := by
  rw [BitVec.toNat_mul, bv64_toNat_ofNat (lt58_lt64 hk), show (8#64).toNat = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt (mul8_lt64 hk), Nat.mul_div_right k (d_true rfl)]
private theorem bv64_add1_mul8_div8 {k : Nat} (hk : k + 1 < 2 ^ 58) :
    ((BitVec.ofNat 64 k + 1#64) * 8#64).toNat / 8 = k + 1 := by
  rw [← BitVec.ofNat_add k 1]; exact bv64_mul8_div8 hk
private theorem bv64_ne0_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv64_sub_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_ofNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]
  have h2 : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by
    rw [Nat.add_comm (2 ^ 64 - b.toNat), ← Nat.add_sub_assoc (Nat.le_of_lt b.isLt),
      Nat.add_comm a.toNat, Nat.add_sub_assoc hle, Nat.add_comm]
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]
private theorem nat_two_mul_or1 (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  rw [show 2 * k = k <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt (d_true (p := 1 < 2 ^ 1) rfl), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mul_comm]
private theorem add_le_of_le_sub {a b c : Nat} (h : a ≤ c - b) (hbc : b ≤ c) : b + a ≤ c := by
  have := Nat.add_le_add_left h b; rwa [Nat.add_sub_of_le hbc] at this
private theorem le_sub_of_add_le_l {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le (Nat.add_comm a b ▸ h)
private theorem inl_natAbs_lt64 {z : Int} (hi : isInlineInt z) : z.natAbs < 2 ^ 64 := by
  by_cases h0 : 0 ≤ z
  · have h1 : (z.natAbs : Int) < ((2 ^ 62 : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg h0]; exact hi.2
    exact Nat.lt_trans (Int.ofNat_lt.mp h1) (d_true rfl)
  · have h1 : -((2 ^ 62 : Nat) : Int) ≤ -(z.natAbs : Int) := by
      cases z with
      | ofNat _ => exact absurd (Int.not_le.mp h0) (Int.not_lt.mpr (Int.natCast_nonneg _))
      | negSucc _ => exact hi.1
    exact Nat.lt_of_le_of_lt (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp h1)) (d_true rfl)
private theorem mul2_succ_lt64 {k : Nat} (hk : k < 2 ^ 58) : 2 * (k + 1) < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hk) (d_true rfl)) (d_true rfl)

theorem bv64_hdr_decode {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1#64) = BitVec.ofNat 64 neg ∧
    (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  have hn58 := maxLimbs_lt58 hn; have hlt1 := mul2_add1_lt64 hn58
  have hlt : 2 * n + neg < 2 ^ 64 :=
    hneg.elim (· ▸ Nat.lt_trans (Nat.lt_succ_self _) hlt1) (· ▸ hlt1)
  have hneg2 : neg < 2 := hneg.elim (· ▸ d_true rfl) (· ▸ d_true rfl)
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_and, bv64_toNat_ofNat hlt, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hneg2, bv64_toNat_ofNat (Nat.lt_trans hneg2 (d_true rfl))]
  · rw [BitVec.toNat_ushiftRight, bv64_toNat_ofNat hlt, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.mul_add_div (d_true (p := 0 < 2) rfl), Nat.div_eq_of_lt hneg2, Nat.add_zero,
      bv64_toNat_ofNat (lt58_lt64 hn58)]

theorem bv64_idx_of_handle {h : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 58)
    (hh : h = BitVec.ofNat 64 (2 * (idx + 1))) :
    ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
    ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
  have h2lt := mul2_succ_lt64 hidx
  have hsh : h >>> (1 : Nat) = BitVec.ofNat 64 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [hh, BitVec.toNat_ushiftRight, bv64_toNat_ofNat h2lt, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.mul_div_right _ (d_true rfl),
      bv64_toNat_ofNat (Nat.lt_trans (Nat.succ_lt_succ hidx) (d_true rfl))]
  have heq : (h >>> (1 : Nat)) - 1#64 = BitVec.ofNat 64 idx := by
    rw [hsh, BitVec.ofNat_add idx 1]; exact BitVec.add_sub_cancel _ _
  exact ⟨heq, heq ▸ bv64_toNat_ofNat (lt58_lt64 hidx)⟩

theorem bv64_handle_of_idx {len : Nat} (hlen : len < 2 ^ 58) :
    let h := (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat)
    h = BitVec.ofNat 64 (2 * (len + 1)) ∧
    h ≠ 0#64 ∧
    (h &&& 1#64) = 0#64 ∧
    (h >>> (1 : Nat)).toNat - 1 = len := by
  dsimp only; have h2lt := mul2_succ_lt64 hlen
  have h1 : (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat) = BitVec.ofNat 64 (2 * (len + 1)) := by
    rw [← BitVec.ofNat_add len 1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,
      bv64_toNat_ofNat (Nat.lt_trans (Nat.succ_lt_succ hlen) (d_true rfl)),
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h2lt, bv64_toNat_ofNat h2lt]
  refine ⟨h1, fun h0 => Nat.ne_of_gt (Nat.mul_pos (d_true rfl) (Nat.succ_pos len))
      (bv64_toNat_ofNat h2lt ▸ congrArg BitVec.toNat (h1.symm.trans h0)), ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_and, bv64_toNat_ofNat h2lt, show (1#64).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
  · rw [h1, BitVec.toNat_ushiftRight, bv64_toNat_ofNat h2lt, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.mul_div_right _ (d_true rfl), Nat.add_sub_cancel]

theorem bv64_shl1_or_neg {n : Nat} {neg : BitVec 64}
    (_hn : n < biMaxLimbs) (hneg : neg = 0#64 ∨ neg = 1#64) :
    (BitVec.ofNat 64 n <<< (1 : Nat)) ||| neg = BitVec.ofNat 64 (2 * n + neg.toNat) := by
  have hn58 := maxLimbs_lt58 _hn
  have h2lt : 2 * n < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) (mul2_add1_lt64 hn58)
  have hsh : (BitVec.ofNat 64 n <<< (1 : Nat)).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, bv64_toNat_ofNat (lt58_lt64 hn58), Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm, Nat.mod_eq_of_lt h2lt]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, hsh]
  rcases hneg with rfl | rfl
  · rw [show (0#64).toNat = 0 from rfl, Nat.or_zero, Nat.add_zero, bv64_toNat_ofNat h2lt]
  · rw [show (1#64).toNat = 1 from rfl, nat_two_mul_or1, bv64_toNat_ofNat (mul2_add1_lt64 hn58)]

theorem bv64_ptr_mul8 (p : BitVec 64) {k : Nat} (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (8 * k) := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem bv64_ptr_add_mul8 (p : BitVec 64) {k1 k2 : Nat} (_h1 : k1 < 2 ^ 58) (_h2 : k2 < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k1) + BitVec.ofNat 64 k2 * (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (k1 + k2)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    Nat.mul_comm k2 8, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem bv64_ptr_add8 (p : BitVec 64) (k : Nat) (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
    ← Nat.mul_succ]

theorem bv64_ptr_add_mul8_one (p : BitVec 64) {k : Nat} (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [bv64_ptr_mul8 p _hk, show (1#64 * 8#64 : BitVec 64) = (8 : BitVec 64) from rfl]
  exact bv64_ptr_add8 p k _hk

theorem bv64_ptr_add_off8 (p : BitVec 64) {k n : Nat} (_hk : k < 2 ^ 58) (_hn : n < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * n) =
      p + BitVec.ofNat 64 (8 * (k + n)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem bv64_add_one_add {k n : Nat} (_hk : k < 2 ^ 58) (_hn : n < 2 ^ 58) :
    BitVec.ofNat 64 k + 1#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (k + 1 + n) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

theorem bv64_inline_both {st : PoolState} {a b : BitVec 64} {za zb : Int}
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hodd : ((a &&& b) &&& 1#64) ≠ 0#64) :
    isInlineInt za ∧ isInlineInt zb :=
  ⟨(BigInt.Denotes.inline_iff hda).mp fun h => hodd (by
      rw [BitVec.and_comm a b, BitVec.and_assoc, h, BitVec.and_zero]),
   (BigInt.Denotes.inline_iff hdb).mp fun h => hodd (by
      rw [BitVec.and_assoc, h, BitVec.and_zero])⟩

theorem biLimbs_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < biLimbs z := by
  unfold biLimbs limbLenNat; simp only [Int.natAbs_ne_zero.mpr hz, ↓reduceIte]; exact Nat.succ_pos _

theorem bv64_inline_mag {z : Int} (hi : isInlineInt z) :
    let a := encodeInline z
    let ua := (a >>> 1#64) ||| (a &&& biSignBit)
    a >>> 63#64 = (if z < 0 then 1#64 else 0#64) ∧
    (if z < 0 then 0#64 - ua else ua).toNat = z.natAbs := by
  dsimp only; have hmag := encodeInline_mag hi; dsimp only at hmag
  exact ⟨encodeInline_shr63 hi, by rw [hmag, bv64_toNat_ofNat (inl_natAbs_lt64 hi)]⟩

/-! ## 1. `bi_pool_init_wp` -/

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
    fsteps
    · ftactic => exact hErr (by assumption)
    · ftactic =>
        rename_i _ m1 hm1
        have hle : scrW.toNat ≤ totalW.toNat := Nat.le_of_not_lt (by assumption)
        have htot58 : totalW.toNat < 2 ^ 58 := hlen ▸ hlt58
        let limbsCap := totalW.toNat - scrW.toNat
        have hcapLe : limbsCap ≤ ws.length := hlen ▸ Nat.sub_le _ _
        have hsubBv : totalW - scrW = BitVec.ofNat 64 limbsCap := bv64_sub_of_le hle
        have hptr : buf + (totalW - scrW) * 8#64 = buf + BitVec.ofNat 64 (8 * limbsCap) := by
          rw [hsubBv]; exact bv64_ptr_mul8 buf (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htot58)
        have htkLen : (ws.take limbsCap).length = limbsCap := List.length_take_of_le hcapLe
        have hdpLen : (ws.drop limbsCap).length = scrW.toNat := by
          rw [List.length_drop, hlen]; exact Nat.sub_sub_self hle
        apply hOk hle m1 ⟨Nat.zero_le _,
          by dsimp only; rw [htkLen]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) htot58,
          by dsimp only; rw [hdpLen]; exact Nat.lt_of_le_of_lt hle htot58⟩
        unfold BiPool.At BiPool.LimbsAt; dsimp only
        rw [htkLen, hdpLen, show BitVec.ofNat 64 scrW.toNat = scrW by simp]
        rw [array64_split2 buf ws limbsCap hcapLe, hptr, hsubBv] at hm1
        fperm hm1

private theorem unpack_inline_set0 {dstXs pk : List (BitVec 64)} {z : Int}
    (hi : isInlineInt z) (hne0 : z ≠ 0) (hdst0 : 0 < dstXs.length)
    (hpk : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs)) :
    limbsVal (pk.take 1) = z.natAbs ∧ pk[0]! ≠ 0#64 := by
  have hlt := inl_natAbs_lt64 hi
  rw [hpk]; rcases dstXs with _ | ⟨x0, rest⟩
  · simp at hdst0
  · simp only [List.set_cons_zero, List.take_succ_cons, List.take_zero,
      limbsVal_singleton, List.getElem!_cons_zero]
    refine ⟨bv64_toNat_ofNat hlt, fun h0 => Int.natAbs_ne_zero.mpr hne0 ?_⟩
    have := congrArg BitVec.toNat h0; rwa [bv64_toNat_ofNat hlt] at this

private theorem pool_hdr_elem {st : PoolState} {a : BitVec 64} {z : Int}
    (hwf1 : st.len ≤ st.limbs.length) (hwf2 : st.limbs.length < 2 ^ 58)
    (hden : BigInt.Denotes st a z) (hev : (a &&& 1#64) = 0#64) :
    let idx := (a >>> (1 : Nat)).toNat - 1
    ∃ (hbound : a.toNat / 2 - 1 < st.limbs.length),
      ¬ isInlineInt z ∧ idx + 1 + biLimbs z ≤ st.len ∧ biLimbs z < biMaxLimbs ∧
      idx = a.toNat / 2 - 1 ∧
      ((a >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
      st.limbs[a.toNat / 2 - 1]'hbound =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) ∧
      (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1#64) =
        BitVec.ofNat 64 (if z < 0 then 1 else 0) ∧
      (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) >>> (1 : Nat)) =
        BitVec.ofNat 64 (biLimbs z) ∧
      limbsVal ((st.limbs.drop (idx + 1)).take (biLimbs z)) = z.natAbs ∧
      st.limbs.getD (idx + biLimbs z) 0#64 ≠ 0#64 := by
  have hni : ¬ isInlineInt z := fun hi => by
    have := BigInt.Denotes.and1_eq_one_of_inline hden hi
    rw [hev] at this; exact absurd this (by decide)
  rcases hden with ⟨hi, _⟩ | ⟨_, _, _, hlen, _, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · let idx := (a >>> (1 : Nat)).toNat - 1
    have hidxEq : idx = a.toNat / 2 - 1 := by
      dsimp only [idx]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hidxLt : idx < st.limbs.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hlen) hwf1)
    have hbound : a.toNat / 2 - 1 < st.limbs.length := hidxEq ▸ hidxLt
    have hget : st.limbs[a.toNat / 2 - 1]'hbound =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
      rw [← C0Grind.list_getD_eq_getElem hbound (d := 0#64), ← hidxEq]; exact hhdr
    have hneg01 : (if z < 0 then 1 else 0) = 0 ∨ (if z < 0 then 1 else 0) = 1 := by
      by_cases hs : z < 0
      · exact Or.inr (ite_eq_left hs)
      · exact Or.inl (ite_eq_right hs)
    have ⟨hdecS, hdecN⟩ := bv64_hdr_decode hnm hneg01
    exact ⟨hbound, hni, hlen, hnm, hidxEq, (bv64_idx_of_handle (Nat.lt_trans hidxLt hwf2) hbv).1,
      hget, hdecS, hdecN, hval, htop⟩

/-! ## 2. `bi_is_neg_wp` -/

theorem bi_is_neg_wp (Γ : Env) :
    ∀ xs m Q X, biIsNegSpec xs m Q X → Func.wp Γ bi_is_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, bi_is_neg, bi_is_neg_body]
  sym =>
    fsteps
    · ftactic =>
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp (by assumption)
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl,
            encodeInline_shr63 hi]; exact hQ
        · exact absurd hi hni
    · ftactic =>
        obtain ⟨hbound, _, _, _, _, _, hget, hdec, _, _, _⟩ :=
          pool_hdr_elem hwf.1 hwf.2.1 hden (by assumption)
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
        clear hm; generalize (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rb at hm0
        sym =>
          fsteps
          ftactic =>
            change Q (st.limbs[a.toNat / 2 - 1]'hbound &&& 1#64, ()) m
            rw [hget, hdec]; by_cases hs : z < 0 <;> simpa [hs] using hQ

/-! ## 3. `bi_limb_len_wp` -/

theorem bi_limb_len_wp (Γ : Env) :
    ∀ xs m Q X, biLimbLenSpec xs m Q X → Func.wp Γ bi_limb_len.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, bi_limb_len, bi_limb_len_body]
  sym =>
    fsteps
    · ftactic =>
        have hz := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz; simpa [biLimbs_zero] using hQ
    · ftactic =>
        have hi := (BigInt.Denotes.inline_iff hden).mp (by assumption)
        have hne0 : z ≠ 0 := fun hz => by have :=
          (BigInt.Denotes.eq_one_iff hden).mpr hz; contradiction
        simpa [biLimbs_inline hi, ite_eq_right hne0] using hQ
    · ftactic =>
        obtain ⟨hbound, _, _, _, _, _, hget, _, hdec, _, _⟩ :=
          pool_hdr_elem hwf.1 hwf.2.1 hden (by assumption)
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
        clear hm; generalize (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rb at hm0
        sym =>
          fsteps
          ftactic =>
            change Q (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat), ()) m
            rw [hget, hdec]; exact hQ

/-! ## 4. `bi_unpack_mag_wp` -/

private theorem bi_unpack_inline_ret {pool dst : BitVec 64} {st : PoolState} {z : Int}
    {dstXs pk : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hi : isInlineInt z) (hne0 : z ≠ 0) (hbl : biLimbs z = 1) (hdstLen : biLimbs z ≤ dstXs.length)
    (hpk_len : pk.length = dstXs.length)
    (hm1 : (cell64 pool st.limbsPtr ⋆
        (array64 st.limbsPtr st.limbs ⋆ (array64 dst pk ⋆ R))) m1)
    (hmagEq : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs))
    (hres : (2#64 ||| encodeInline z >>> 63#64) =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0))
    (hQ : ∀ dstXs' m', dstXs'.length = dstXs.length →
        limbsVal (dstXs'.take (biLimbs z)) = z.natAbs →
        (0 < biLimbs z → dstXs'[biLimbs z - 1]! ≠ 0#64) →
        (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
          array64 dst dstXs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0), ()) m') :
    Q (2#64 ||| encodeInline z >>> 63#64, ()) m1 := by
  have ⟨htake, hnz⟩ :=
    unpack_inline_set0 hi hne0 (by rw [hbl] at hdstLen; exact hdstLen) hmagEq
  have hret := hQ pk m1 hpk_len (by rw [hbl]; exact htake)
    (fun _ => by rw [hbl]; exact hnz) (by fperm hm1)
  rwa [hres]

theorem bi_unpack_mag_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biUnpackMagSpec xs m Q X → Func.wp Γ bi_unpack_mag.body xs m Q X := by
  rintro ⟨pool, a, dst, ⟨⟩⟩ m Q X ⟨st, z, dstXs, R, hwf, hden, hdstLen, hm, hQ⟩
  dsimp only [Func.wp, bi_unpack_mag, bi_unpack_mag_body]
  sym =>
    fsteps
    · ftactic =>
        have hz : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz
        have hret := hQ dstXs m rfl
          (by simp only [biLimbs_zero, List.take_zero, limbsVal, Int.natAbs_zero])
          (fun h => by rw [biLimbs_zero] at h; exact absurd h (Nat.lt_irrefl 0)) hm
        simpa [biLimbs_zero] using hret
    · ftactic =>
        have hi := (BigInt.Denotes.inline_iff hden).mp (by assumption)
        have hne0 : z ≠ 0 :=
          fun hz => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hden).mpr hz)
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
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
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh]; simp only [hneg, ↓reduceIte]; exact d_true rfl
              exact bi_unpack_inline_ret hi hne0 hbl hdstLen hpk_len hm1
                (by simpa only [hmagEq] using hpk_eq) hres hQ
        · exact absurd hi hni
    · ftactic =>
        have hi := (BigInt.Denotes.inline_iff hden).mp (by assumption)
        have hne0 : z ≠ 0 :=
          fun hz => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hden).mpr hz)
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
          have hsh0 : encodeInline z >>> 63#64 = 0#64 := by assumption
          have hnn : ¬ z < 0 := fun hlt => by
            rw [hsh] at hsh0; simp only [hlt, ↓reduceIte] at hsh0; exact absurd hsh0 (d_true rfl)
          sym =>
            fsteps
            ftactic =>
              rename_i m1 pk hpk_eq hpk_len hm1
              have hmagEq : (encodeInline z >>> (1 : Nat) |||
                  encodeInline z &&& 0x8000000000000000#64) = BitVec.ofNat 64 z.natAbs := by
                simpa [hnn, biSignBit] using hmag
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh0]; simp only [hnn, ↓reduceIte]; exact d_true rfl
              exact bi_unpack_inline_ret hi hne0 hbl hdstLen hpk_len hm1
                (by simpa only [hmagEq] using hpk_eq) hres hQ
        · exact absurd hi hni
    · ftactic =>
        let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
        obtain ⟨hbound, _, hlen, hnm, _, hidxBv, hget, _, hdecN, hval, htop⟩ :=
          pool_hdr_elem hwf.1 hwf.2.1 hden (by assumption)
        have hlenL := Nat.le_trans hlen hwf.1
        have hidx58 := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_trans (Nat.le_add_right _ n) hlenL)) hwf.2.1
        have hsp := array64_split3 st.limbsPtr st.limbs (idx + 1) n hlenL
        obtain ⟨srcSlice, hsrcDef⟩ : ∃ s, s = (st.limbs.drop (idx + 1)).take n := ⟨_, rfl⟩
        rw [← hsrcDef] at hsp
        have hsrcLen : srcSlice.length = n := by
          rw [hsrcDef, List.length_take, List.length_drop,
            Nat.min_eq_left (le_sub_of_add_le_l hlenL)]
        have hptrSrc : st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64 =
            st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := by
          rw [hidxBv]; exact bv64_ptr_add_mul8_one st.limbsPtr hidx58
        have hnbv : (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat = n := by
          rw [hget, hdecN]; exact bv64_toNat_ofNat (lt58_lt64 (maxLimbs_lt58 hnm))
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hCopy ⟨dstXs, srcSlice, cell64 pool st.limbsPtr ⋆
              array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
              array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + n)))
                (st.limbs.drop (idx + 1 + n)) ⋆ R,
              by change (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ≤ dstXs.length
                 rw [hnbv]; exact hdstLen,
              by change (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ≤ srcSlice.length
                 rw [hnbv, hsrcLen]; exact Nat.le_refl _, ?_, ?_⟩
            · dsimp only [vals, Arg.val]
              change (array64 dst dstXs ⋆
                array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                  srcSlice ⋆ _) m
              rw [hptrSrc]; rw [hsp] at hm; fperm hm
            · intro m' hm'; dsimp only [vals, Arg.val] at hm'
              obtain ⟨dstXs', hdst'Def⟩ : ∃ s, s = srcSlice.take n ++ dstXs.drop n := ⟨_, rfl⟩
              have hdl' : dstXs'.length = dstXs.length := by
                rw [hdst'Def, List.length_append, List.length_take, List.length_drop, hsrcLen,
                  Nat.min_self, Nat.add_sub_of_le hdstLen]
              have htk_eq : dstXs'.take n = srcSlice := by
                rw [hdst'Def, List.take_of_length_le (Nat.le_of_eq hsrcLen)]
                have := List.take_left (l₁ := srcSlice) (l₂ := dstXs.drop n); rwa [hsrcLen] at this
              have htop' : 0 < n → dstXs'[n - 1]! ≠ 0#64 := fun hpos => by
                have hnm1 := Nat.sub_lt hpos Nat.zero_lt_one
                have hlt1 : n - 1 < (dstXs'.take n).length := by rw [htk_eq, hsrcLen]; exact hnm1
                rw [show dstXs'[n - 1]! = (dstXs'.take n)[n - 1]! by
                      rw [getElem!_pos dstXs' (n - 1) (hdl' ▸ Nat.lt_of_lt_of_le hnm1 hdstLen),
                        getElem!_pos (dstXs'.take n) (n - 1) hlt1, List.getElem_take],
                    htk_eq, getElem!_pos srcSlice (n - 1) (hsrcLen ▸ hnm1)]
                simp only [hsrcDef, List.getElem_take, List.getElem_drop]
                have hidxn : idx + 1 + (n - 1) = idx + n := by
                  rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hpos]
                have hltL : idx + n < st.limbs.length :=
                  Nat.lt_of_lt_of_le (Nat.add_right_comm idx n 1 ▸ Nat.lt_succ_self _) hlenL
                have heqEl : st.limbs[idx + 1 + (n - 1)]'(hidxn ▸ hltL) = st.limbs[idx + n]'hltL :=
                  by congr 1
                rw [heqEl, ← C0Grind.list_getD_eq_getElem hltL (d := 0#64)]; exact htop
              have hm_rest : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
                  array64 dst dstXs' ⋆ R) m' := by
                rw [hsp]; change (array64 dst (srcSlice.take
                    (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ++
                  dstXs.drop (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat) ⋆
                  array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                    srcSlice ⋆ _) m' at hm'
                rw [hptrSrc, hnbv, ← hdst'Def] at hm'; fperm hm'
              dsimp only [wp]; change Q (st.limbs[a.toNat / 2 - 1]'hbound, ()) m'; rw [hget]
              exact hQ dstXs' m' hdl' (by rw [htk_eq, hsrcDef]; exact hval) htop' hm_rest

/-! ## 5. `bi_from_mag1_wp` -/

private theorem bi_from_mag1_alloc_step {pool neg mag : BitVec 64} {st : PoolState}
    {pk0 pk1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64) (hfree : 2 ≤ st.limbs.length - st.len)
    (hmag_ne : mag ≠ 0#64)
    (hni : ¬ isInlineInt (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)))
    (hpk0 : pk0 = st.limbs.set st.len (2#64 ||| neg))
    (hpk1 : pk1 = pk0.set (st.len + 1) mag)
    (hm1 : (cell64 pool st.limbsPtr ⋆
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len + 2#64) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        array64 st.limbsPtr pk1 ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m1)
    (hQ : let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ R) m' → Q (res, ()) m') :
    Q ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64, ()) m1 := by
  have hpos := bv64_ne0_pos hmag_ne
  have hlen2 := add_le_of_le_sub hfree hwf.1
  have hlen0Lt := Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hlen2
  have hlen1Lt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen2
  obtain ⟨z, hzDef⟩ : ∃ x : Int,
    x = if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int) := ⟨_, rfl⟩
  rw [← hzDef] at hni hQ
  have hnatAbs : z.natAbs = mag.toNat := by rw [hzDef]; rcases hneg with rfl | rfl <;> simp
  have hbl : biLimbs z = 1 :=
    by unfold biLimbs; rw [hnatAbs]; exact limbLenNat_eq_one_of_pos_lt hpos mag.isLt
  have hlen' : pk1.length = st.limbs.length := by rw [hpk1, hpk0]; simp
  have hwf' : PoolState.Wf { st with len := st.len + 2, limbs := pk1 } :=
    ⟨hlen' ▸ hlen2, hlen' ▸ hwf.2.1, hwf.2.2⟩
  have hExt : st.Extends { st with len := st.len + 2, limbs := pk1 } :=
    ⟨rfl, rfl, hlen', rfl, Nat.le_add_right st.len 2, by
      dsimp only; rw [hpk1, hpk0, pool_set_extends_take (Nat.le_succ st.len),
        pool_set_extends_take (Nat.le_refl st.len)]⟩
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (Nat.lt_of_le_of_lt hwf.1 hwf.2.1)
  have hden' : BigInt.Denotes { st with len := st.len + 2, limbs := pk1 }
      ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
    refine Or.inr ⟨hni, hresNe, hresEv, by dsimp only; rw [hresIdx, hbl]; exact Nat.le_refl _,
      hbl ▸ Nat.le_refl 1, by rw [hbl]; exact d_true rfl, by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
    · dsimp only; rw [hresIdx, hbl, C0Grind.list_getD_eq_getElem (hlen' ▸ hlen0Lt)]
      simp only [hpk1, hpk0, List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self st.len)),
        List.getElem_set_self, hzDef]
      rcases hneg with rfl | rfl
      · simp only [↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg _)]; exact d_true rfl
      · have hlt0 : -(mag.toNat : Int) < 0 := Int.neg_lt_neg (Int.natCast_pos.mpr hpos)
        simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte, hlt0]; exact d_true rfl
    · dsimp only; rw [hresIdx, hbl,
        show (pk1.drop (st.len + 1)).take 1 = [mag] by
          rw [List.drop_eq_getElem_cons (hlen' ▸ hlen1Lt), List.take_succ_cons,
            List.take_zero]; simp [hpk1],
        limbsVal_singleton, hnatAbs]
    · dsimp only; rw [hresIdx, hbl, C0Grind.list_getD_eq_getElem (hlen' ▸ hlen1Lt)]; simp [hpk1,
        hmag_ne]
  apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
    { st with len := st.len + 2, limbs := pk1 } m1 hwf' hExt (Nat.le_refl _) rfl hresNe hden'
  unfold BiPool.LimbsAt; dsimp only; rw [hlen']; rw [← BitVec.ofNat_add st.len 2] at hm1; fperm hm1

theorem bi_from_mag1_wp (Γ : Env) :
    ∀ xs m Q X, biFromMag1Spec xs m Q X → Func.wp Γ bi_from_mag1.body xs m Q X := by
  rintro ⟨pool, neg, mag, ⟨⟩⟩ m Q X ⟨st, R, hwf, hneg, hfree, hm, hQ⟩
  unfold PoolState.freeLimbs at hfree
  have hm_orig := hm
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hlen2 : st.len + 2 ≤ st.limbs.length := add_le_of_le_sub hfree hwf1
  have hlen0Lt : st.len < st.limbs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hlen2
  have hlen1Lt : st.len + 1 < st.limbs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen2
  have hbound0 : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 < st.limbs.length := by
    rw [bv64_mul8_div8 (Nat.lt_trans hlen0Lt hwf2)]; exact hlen0Lt
  have hbound1 : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 < st.limbs.length := by
    rw [bv64_add1_mul8_div8 (Nat.lt_trans hlen1Lt hwf2)]; exact hlen1Lt
  have hm0 : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      (cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m := by
    unfold BiPool.LimbsAt at hm; fperm hm
  clear hm
  generalize hRm1 : (cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R) = Rm1 at hm0
  dsimp only [Func.wp, bi_from_mag1, bi_from_mag1_body]
  sym =>
    fsteps
    · ftactic =>
        have hmag0 : mag = 0#64 := by assumption
        subst hmag0
        rw [show (if neg = 0#64 then ((0#64).toNat : Int) else -((0#64).toNat : Int)) = 0 by
          rcases hneg with rfl | rfl <;> rfl] at hQ
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ 2) rfl (d_true rfl)
          (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm_orig
    · ftactic =>
        have hneg0 : neg = 0#64 := by assumption
        have hlt : mag.toNat < 2 ^ 62 := by assumption
        rw [show (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
          (mag.toNat : Int) by
          simp [hneg0]] at hQ
        have hi : isInlineInt (mag.toNat : Int) :=
          ⟨Int.le_trans (d_true rfl) (Int.natCast_nonneg _), Int.ofNat_lt.mpr hlt⟩
        change Q ((mag <<< 1#64) ||| 1#64, ()) m
        rw [show (mag <<< 1#64) ||| 1#64 = encodeInline (mag.toNat : Int) by
          rw [encodeInline_of_nonneg hlt, show BitVec.ofNat 64 mag.toNat = mag by simp]]
        exact hQ (encodeInline (mag.toNat : Int)) st m hwf (PoolState.Extends.refl st)
          (Nat.le_add_right _ 2) rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm_orig
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hneg0 : neg = 0#64 := by assumption
        have hge := Nat.le_of_not_lt (by assumption : ¬ mag.toNat < 2 ^ 62)
        have hni : ¬ isInlineInt (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) :=
          by
          simp only [hneg0, ↓reduceIte]; intro hi; exact Nat.not_lt_of_ge hge (Int.ofNat_lt.mp hi.2)
        rw [← hRm1] at hm2
        exact bi_from_mag1_alloc_step hwf hneg hfree (by assumption) hni hpk0 hpk1 (by fperm hm2) hQ
    · ftactic =>
        have hneg1 := hneg.resolve_left (by assumption); have hle : mag.toNat ≤ 2 ^ 62 :=
          by assumption
        have hpos := bv64_ne0_pos (by assumption : mag ≠ 0#64)
        rw [show (if neg = 0#64 then
          (mag.toNat : Int) else -(mag.toNat : Int)) = -(mag.toNat : Int) by
          simp [hneg1]] at hQ
        have hi : isInlineInt (-(mag.toNat : Int)) :=
          ⟨Int.neg_le_neg (Int.ofNat_le.mpr hle),
            Int.lt_trans (Int.neg_lt_neg (Int.natCast_pos.mpr hpos)) (d_true rfl)⟩
        change Q (((0#64 - mag) <<< 1#64) ||| 1#64, ()) m
        rw [show ((0#64 - mag) <<< 1#64) ||| 1#64 = encodeInline (-(mag.toNat : Int)) by
          rw [encodeInline_of_neg hpos hle, show BitVec.ofNat 64 mag.toNat = mag by simp]]
        exact hQ (encodeInline (-(mag.toNat : Int))) st m hwf (PoolState.Extends.refl st)
          (Nat.le_add_right _ 2) rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm_orig
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hneg1 := hneg.resolve_left (by assumption)
        have hgt := Nat.lt_of_not_ge (by assumption : ¬ mag.toNat ≤ 2 ^ 62)
        have hni : ¬ isInlineInt (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) :=
          by
          simp only [hneg1, show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]; intro hi
          exact Nat.not_lt_of_ge (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp hi.1)) hgt
        rw [← hRm1] at hm2
        exact bi_from_mag1_alloc_step hwf hneg hfree (by assumption) hni hpk0 hpk1 (by fperm hm2) hQ

/-! ## 6. `bi_pack_limbs_wp` -/

private theorem limbLenNat_eq_of_bounds {v k : Nat}
    (hlo : 2 ^ (64 * k) ≤ v) (hhi : v < 2 ^ (64 * (k + 1))) : limbLenNat v = k + 1 := by
  have hne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo)
  unfold limbLenNat; simp only [hne, ↓reduceIte]
  have hle : k ≤ v.log2 / 64 := by
    have := Nat.div_le_div_right (c := 64) ((Nat.le_log2 hne).mpr hlo)
    rwa [Nat.mul_div_right k (d_true rfl)] at this
  exact congrArg (· + 1) (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
    ((Nat.log2_lt hne).mpr hhi))) hle)

private theorem trimLenLoop_eq_limbLenNat (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) := by
  have hle := Nat.le_trans (trimLenLoop_le xs n) hn; have hval := limbsVal_trimLenLoop xs n hn
  cases htn : trimLenLoop xs n with
  | zero => rw [(trimLenLoop_eq_zero_iff xs n hn).mp htn]; rfl
  | succ k =>
    have hlast := getLast_take_ne_zero xs n (htn ▸ Nat.succ_pos k) hn
    rw [htn] at hlast hle hval
    have hlen := List.length_take_of_le hle
    have hne : xs.take (k + 1) ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    have hlb : 2 ^ (64 * k) ≤ limbsVal (xs.take (k + 1)) := by
      rw [list_getLast!_eq_getLast _ hne] at hlast
      simpa [hlen] using limbsVal_ge_pow_of_nonzero_last hne hlast
    rw [← hval]; exact (limbLenNat_eq_of_bounds (k := k) hlb (limbsVal_take_lt_pow xs (k + 1))).symm

private theorem bi_pack_limbs_multi_finish {pool neg : BitVec 64} {st : PoolState}
    {srcXs limbs0 limbs' : List (BitVec 64)} {srcPtr : BitVec 64}
    {v tn : Nat} {z : Int}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (htnLeSrc : tn ≤ srcXs.length)
    (htv : limbsVal (srcXs.take tn) = v)
    (hnz : srcXs[tn - 1]! ≠ 0#64)
    (hzDef : z = if neg = 0#64 then (v : Int) else -(v : Int))
    (htnDef : tn = biLimbs z)
    (hmax' : tn < biMaxLimbs)
    (hfree' : tn + 1 ≤ st.limbs.length - st.len)
    (hge2' : 2 ≤ tn)
    (hlimbs0 : limbs0 = st.limbs.set st.len ((BitVec.ofNat 64 tn <<< 1#64) ||| neg))
    (hlimbs' : limbs' = limbs0.take (st.len + 1) ++ srcXs.take tn ++ limbs0.drop (st.len + 1 + tn))
    (hm3 : (cell64 pool st.limbsPtr ⋆
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        array64 st.limbsPtr limbs' ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
         array64 srcPtr srcXs ⋆ R)) m3)
    (hQ : ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ array64 srcPtr srcXs ⋆ R) m' →
        Q (res, ()) m') :
    Q ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64, ()) m3 := by
  have hlenAll : st.len + 1 + tn ≤ st.limbs.length := by
    have := add_le_of_le_sub hfree' hwf.1; rwa [Nat.add_comm tn 1, ← Nat.add_assoc] at this
  have hlen1Le := Nat.le_trans (Nat.le_add_right _ tn) hlenAll
  have hlen0Lt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen1Le
  have htnPos : 0 < tn := Nat.lt_of_lt_of_le (d_true rfl) hge2'
  have htnm1Lt := Nat.sub_lt htnPos Nat.zero_lt_one
  have hnatAbs : z.natAbs = v := by
    rw [hzDef]; rcases hneg with rfl | rfl <;>
      simp only [↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg,
        show ¬(1#64 = 0#64) from d_true rfl]
  have hlimbs0Len : limbs0.length = st.limbs.length := by rw [hlimbs0, List.length_set]
  have hlimbs'Len : limbs'.length = st.limbs.length := by
    rw [hlimbs', List.length_append, List.length_append, List.length_take, List.length_take,
      List.length_drop, hlimbs0Len, Nat.min_eq_left hlen1Le, Nat.min_eq_left htnLeSrc,
      Nat.add_sub_of_le hlenAll]
  have hlenBv := bv64_add_one_add (Nat.lt_of_le_of_lt hwf.1 hwf.2.1) (maxLimbs_lt58 hmax')
  have hwf' : PoolState.Wf { st with len := st.len + 1 + tn, limbs := limbs' } :=
    ⟨hlimbs'Len ▸ hlenAll, hlimbs'Len ▸ hwf.2.1, hwf.2.2⟩
  have hExt : st.Extends { st with len := st.len + 1 + tn, limbs := limbs' } :=
    ⟨rfl, rfl, hlimbs'Len, rfl, Nat.le_trans (Nat.le_succ st.len) (Nat.le_add_right _ tn), by
      dsimp only; rw [hlimbs', List.append_assoc,
        List.take_append_of_le_length (by
          rw [List.length_take, hlimbs0Len, Nat.min_eq_left hlen1Le]; exact Nat.le_succ _),
        List.take_take, Nat.min_eq_left (Nat.le_succ st.len), hlimbs0]
      exact pool_set_extends_take (Nat.le_refl st.len)⟩
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (Nat.lt_of_le_of_lt hwf.1 hwf.2.1)
  have hvGe : 2 ^ 64 ≤ v := by
    have hneNil : srcXs.take tn ≠ [] := fun h => by
      have hl := List.length_take_of_le htnLeSrc; rw [h] at hl; exact Nat.ne_of_gt htnPos hl.symm
    have hlast : (srcXs.take tn).getLast hneNil ≠ 0#64 := by
      rw [List.getLast_eq_getElem, List.getElem_take]; simp only [List.length_take_of_le htnLeSrc]
      rwa [getElem!_pos srcXs (tn - 1) (Nat.lt_of_lt_of_le htnm1Lt htnLeSrc)] at hnz
    have hlb := limbsVal_ge_pow_of_nonzero_last hneNil hlast
    rw [List.length_take_of_le htnLeSrc, htv] at hlb
    exact Nat.le_trans (Nat.pow_le_pow_right (d_true rfl)
      (Nat.mul_one 64 ▸ Nat.mul_le_mul_left 64 (Nat.le_sub_of_add_le hge2'))) hlb
  have hvPos : 0 < v := Nat.lt_of_lt_of_le (d_true rfl) hvGe
  have hni : ¬ isInlineInt z := by
    rw [hzDef]; rcases hneg with rfl | rfl
    · simp only [↓reduceIte]; intro hi
      exact Nat.not_lt_of_ge (Nat.le_trans (d_true rfl) hvGe) (Int.ofNat_lt.mp hi.2)
    · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]; intro hi
      exact Nat.not_lt_of_ge (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp hi.1))
        (Nat.lt_of_lt_of_le (d_true rfl) hvGe)
  have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 :=
    List.length_take_of_le (hlimbs0Len ▸ hlen1Le)
  have hl2 : (srcXs.take tn).length = tn := List.length_take_of_le htnLeSrc
  have hden' : BigInt.Denotes { st with len := st.len + 1 + tn, limbs := limbs' }
      ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
    refine Or.inr ⟨hni, hresNe, hresEv, by dsimp only; rw [hresIdx, ← htnDef]; exact Nat.le_refl _,
      htnDef ▸ Nat.le_trans (d_true rfl) hge2', htnDef ▸ hmax', by rw [hresIdx]; exact hresEq,
      ?_, ?_, ?_⟩
    · dsimp only; rw [hresIdx, ← htnDef, C0Grind.list_getD_eq_getElem (hlimbs'Len ▸ hlen0Lt)]
      have h1 : limbs'[st.len]'(hlimbs'Len ▸ hlen0Lt) =
          (limbs0.take (st.len + 1))[st.len]'(by rw [hl1]; exact Nat.lt_succ_self st.len) := by
        simp only [hlimbs', List.append_assoc]
        rw [List.getElem_append_left (by rw [hl1]; exact Nat.lt_succ_self st.len)]
      rw [h1, List.getElem_take]; simp only [hlimbs0, List.getElem_set_self]
      rw [show (BitVec.ofNat 64 tn <<< 1#64) = (BitVec.ofNat 64 tn <<< (1 : Nat)) from rfl,
        bv64_shl1_or_neg hmax' hneg, hzDef]
      rcases hneg with rfl | rfl
      · simp only [↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg v)]; rfl
      · have hlt0 : -(v : Int) < 0 := Int.neg_lt_neg (Int.natCast_pos.mpr hvPos)
        simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte, hlt0]; rfl
    · dsimp only; rw [hresIdx, ← htnDef]
      have hd := List.drop_left (l₁ := limbs0.take (st.len + 1))
        (l₂ := srcXs.take tn ++ limbs0.drop (st.len + 1 + tn))
      have ht := List.take_left (l₁ := srcXs.take tn) (l₂ := limbs0.drop (st.len + 1 + tn))
      rw [hl1] at hd; rw [hl2] at ht
      have hsl : (limbs'.drop (st.len + 1)).take tn = srcXs.take tn := by
        simp only [hlimbs', List.append_assoc]; rw [hd, ht]
      rw [hsl]; exact htv.trans hnatAbs.symm
    · dsimp only
      have hltN : st.len + tn < limbs'.length :=
        hlimbs'Len ▸ Nat.lt_of_lt_of_le
          (Nat.add_right_comm st.len tn 1 ▸ Nat.lt_succ_self _) hlenAll
      have hge1 : st.len + 1 ≤ st.len + tn :=
        Nat.add_le_add_left (Nat.le_trans (d_true rfl) hge2') _
      have hsubEq : st.len + tn - (st.len + 1) = tn - 1 := by
        rw [Nat.add_comm st.len tn, Nat.add_comm st.len 1, Nat.add_sub_add_right]
      rw [hresIdx, ← htnDef, C0Grind.list_getD_eq_getElem hltN]
      have hget : limbs'[st.len + tn]'hltN = srcXs[tn - 1]'(Nat.lt_of_lt_of_le htnm1Lt htnLeSrc) :=
        by
        simp only [hlimbs', List.append_assoc]
        rw [List.getElem_append_right (by rw [hl1]; exact hge1),
          List.getElem_append_left (by rw [hl1, hsubEq, hl2]; exact htnm1Lt), List.getElem_take]
        congr 1; rw [hl1, hsubEq]
      rw [hget]; rwa [getElem!_pos srcXs (tn - 1) (Nat.lt_of_lt_of_le htnm1Lt htnLeSrc)] at hnz
  apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
    { st with len := st.len + 1 + tn, limbs := limbs' } m3 hwf' hExt
    (by dsimp only; rw [← htnDef, Nat.add_right_comm]; exact Nat.le_refl _) rfl hresNe hden'
  unfold BiPool.LimbsAt; dsimp only; rw [hlimbs'Len]; rw [hlenBv] at hm3; fperm hm3

private c0_subexpr! bi_pack_limbs_multi_sub from bi_pack_limbs_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF]

private theorem bi_pack_limbs_multi_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pool neg src : BitVec 64} {st : PoolState} {srcXs : List (BitVec 64)}
    {v tn : Nat} {z : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (htnLeSrc : tn ≤ srcXs.length)
    (htv : limbsVal (srcXs.take tn) = v)
    (hnz : srcXs[tn - 1]! ≠ 0#64)
    (hzDef : z = if neg = 0#64 then (v : Int) else -(v : Int))
    (htnDef : tn = biLimbs z)
    (hmax : tn < biMaxLimbs)
    (hfree : tn + 1 ≤ st.limbs.length - st.len)
    (hge2 : 2 ≤ tn)
    (htnToNat : (BitVec.ofNat 64 tn).toNat = tn)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 src srcXs ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
      st'.scratch = st.scratch →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (bi_pack_limbs_multi_sub pool neg src (BitVec.ofNat 64 tn)) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hlenAll : st.len + 1 + tn ≤ st.limbs.length := by
    have := add_le_of_le_sub hfree hwf1; rwa [Nat.add_comm tn 1, ← Nat.add_assoc] at this
  have hlen1Le : st.len + 1 ≤ st.limbs.length := Nat.le_trans (Nat.le_add_right _ tn) hlenAll
  have hlen58 : st.len < 2 ^ 58 := Nat.lt_of_le_of_lt hwf1 hwf2
  have hm0 : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      array64 src srcXs ⋆
      (cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m := by
    unfold BiPool.LimbsAt at hm; fperm hm
  clear hm
  generalize hRsc : (cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R) = Rsc at hm0
  dsimp only [bi_pack_limbs_multi_sub]
  sym =>
    fsteps
    · ftactic =>
        have hc' : biMaxLimbs ≤ tn % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt (lt58_lt64 (maxLimbs_lt58 hmax))] at hc'
        exact absurd hmax (Nat.not_lt_of_ge hc')
    · ftactic =>
        rename_i m1 pk0 hpk0 hpk0Len hm1
        clear hm0
        have hsp := array64_split3 st.limbsPtr pk0 (st.len + 1) tn (hpk0Len ▸ hlenAll)
        obtain ⟨dstSlice, hdstDef⟩ : ∃ s, s = (pk0.drop (st.len + 1)).take tn := ⟨_, rfl⟩
        rw [← hdstDef] at hsp
        have hdstLen : dstSlice.length = tn := by
          rw [hdstDef, List.length_take, List.length_drop, hpk0Len,
            Nat.min_eq_left (le_sub_of_add_le_l hlenAll)]
        have hptrDst := bv64_ptr_add_mul8_one st.limbsPtr hlen58
        refine wp_call_spec hCopy ?_
        dsimp only [vals, Arg.val]
        refine ⟨dstSlice, srcXs,
          cell64 pool st.limbsPtr ⋆
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          array64 st.limbsPtr (pk0.take (st.len + 1)) ⋆
          array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1 + tn)))
            (pk0.drop (st.len + 1 + tn)) ⋆ Rsc,
          by change (BitVec.ofNat 64 tn).toNat ≤ dstSlice.length
             rw [htnToNat, hdstLen]; exact Nat.le_refl _,
          by change (BitVec.ofNat 64 tn).toNat ≤ srcXs.length; rw [htnToNat]; exact htnLeSrc,
          ?_, ?_⟩
        · change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
            dstSlice ⋆ array64 src srcXs ⋆ _) m1
          rw [hptrDst]; rw [hsp] at hm1; fperm hm1
        · intro m2 hm2
          clear hm1
          obtain ⟨limbs', hlimbs'Def⟩ :
              ∃ l, l = pk0.take (st.len + 1) ++ srcXs.take tn ++
                pk0.drop (st.len + 1 + tn) := ⟨_, rfl⟩
          have hdstUpd : srcXs.take (BitVec.ofNat 64 tn).toNat ++
              dstSlice.drop (BitVec.ofNat 64 tn).toNat = srcXs.take tn := by
            rw [htnToNat, List.drop_eq_nil_of_le (Nat.le_of_eq hdstLen), List.append_nil]
          have hm2Re : (cell64 pool st.limbsPtr ⋆
              cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
              array64 st.limbsPtr limbs' ⋆ array64 src srcXs ⋆ Rsc) m2 := by
            change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
              (srcXs.take (BitVec.ofNat 64 tn).toNat ++
                dstSlice.drop (BitVec.ofNat 64 tn).toNat) ⋆
              array64 src srcXs ⋆ _) m2 at hm2
            rw [hptrDst, hdstUpd] at hm2
            have hjn := array64_join3 st.limbsPtr (pk0.take (st.len + 1))
              (srcXs.take tn) (pk0.drop (st.len + 1 + tn)) (st.len + 1) tn
              (List.length_take_of_le (hpk0Len ▸ hlen1Le)) (List.length_take_of_le htnLeSrc)
            rw [hlimbs'Def, ← hjn]; fperm hm2
          clear hm2
          sym =>
            fsteps
            ftactic =>
              rename_i m3 hm3
              rw [← hRsc] at hm3
              have hm3' : (cell64 pool st.limbsPtr ⋆
                  cell64 (pool + 8#64)
                    (BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn) ⋆
                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  array64 st.limbsPtr limbs' ⋆
                  (cell64 (pool + 24#64) st.scratchPtr ⋆
                   cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                   array64 src srcXs ⋆ R)) m3 := by
                fperm hm3
              exact bi_pack_limbs_multi_finish hwf hneg htnLeSrc htv hnz hzDef htnDef
                hmax hfree hge2 hpk0 hlimbs'Def hm3' hQ

theorem bi_pack_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biPackLimbsSpec xs m Q X → Func.wp Γ bi_pack_limbs.body xs m Q X := by
  rintro ⟨pool, neg, src, n, ⟨⟩⟩ m Q X ⟨st, srcXs, R, hwf, hneg, hnLe, hmax0, hfree0, hm, hQ0⟩
  unfold PoolState.freeLimbs at hfree0
  obtain ⟨v, hvDef⟩ : ∃ k, k = limbsVal (srcXs.take n.toNat) := ⟨_, rfl⟩
  obtain ⟨z, hzDef⟩ : ∃ x : Int, x = if neg = 0#64 then (v : Int) else -(v : Int) := ⟨_, rfl⟩
  rw [← hvDef, ← hzDef] at hmax0 hfree0 hQ0
  obtain ⟨tn, htnDef⟩ : ∃ k, k = biLimbs z := ⟨_, rfl⟩
  have hmax : tn < biMaxLimbs := htnDef ▸ hmax0
  have hfree : tn + 1 ≤ st.limbs.length - st.len := htnDef ▸ hfree0
  have hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
      st'.scratch = st.scratch →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
      Q (res, ()) m' := hQ0
  clear hmax0 hfree0 hQ0
  have hnatAbs : z.natAbs = v := by
    rw [hzDef]; rcases hneg with rfl | rfl <;> simp only [↓reduceIte,
      Int.natAbs_natCast, Int.natAbs_neg, show ¬ (1#64 : BitVec 64) = 0#64 by decide]
  have htnEq : trimLenLoop srcXs n.toNat = tn := by
    rw [htnDef]; unfold biLimbs; rw [hnatAbs, hvDef]
    exact trimLenLoop_eq_limbLenNat srcXs n.toNat hnLe
  have htnLeSrc : tn ≤ srcXs.length := htnEq ▸ Nat.le_trans (trimLenLoop_le srcXs n.toNat) hnLe
  have htnToNat : (BitVec.ofNat 64 tn).toNat = tn :=
    bv64_toNat_ofNat (lt58_lt64 (maxLimbs_lt58 hmax))
  dsimp only [Func.wp, bi_pack_limbs, bi_pack_limbs_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_spec hTrim ?_
      dsimp only [vals, Arg.val]
      refine ⟨srcXs, BiPool.LimbsAt pool st ⋆ R, hnLe, by fperm hm, ?_⟩
      rw [htnEq]
      sym =>
        fsteps
        · ftactic =>
            have h0 : tn = 0 := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 tn = 0#64)
              rwa [htnToNat] at h
            have hv0 : v = 0 :=
              hvDef ▸ (trimLenLoop_eq_zero_iff srcXs n.toNat hnLe).mp (by rw [htnEq, h0])
            have hz0 : z = 0 := by
              rw [hzDef, hv0]; rcases hneg with rfl | rfl <;> simp only [↓reduceIte,
                Int.natCast_zero, Int.neg_zero, show ¬(1#64 = 0#64) from d_true rfl]
            rw [hz0] at hQ
            exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _) rfl
              (d_true rfl) (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
        · ftactic =>
            have h1 : tn = 1 := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 tn = 1#64)
              rwa [htnToNat] at h
            have hsrcPos : 0 < srcXs.length := by rw [h1] at htnLeSrc; exact htnLeSrc
            have hvEq : v = (srcXs[0]'hsrcPos).toNat := by
              have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe; rw [htnEq, h1, ← hvDef] at htv
              rcases srcXs with _ | ⟨x0, rest⟩
              · simp at hsrcPos
              · simp only [List.take_succ_cons, List.take_zero,
                  limbsVal_singleton] at htv; exact htv.symm
            have hmSrc : (array64 src srcXs ⋆ (BiPool.LimbsAt pool st ⋆ R)) m := by fperm hm
            sym =>
              fsteps
              ftactic =>
                refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val]
                refine ⟨st, array64 src srcXs ⋆ R, hwf, hneg,
                  by unfold PoolState.freeLimbs; rwa [h1] at hfree,
                  by fperm hm, fun res st' m' hwf' hExt hlen' hscr' hne' hden' hm' => ?_⟩
                rw [show srcXs[0 / 8]'hsrcPos = srcXs[0]'hsrcPos from rfl, ← hvEq, ← hzDef] at hden'
                exact hQ res st' m' hwf' hExt
                  (by rw [← htnDef, h1]; exact hlen') hscr' hne' hden' (by fperm hm')
        · ftactic =>
            have hne0 : tn ≠ 0 := fun h0 => (by assumption : BitVec.ofNat 64 tn ≠ 0#64) (h0 ▸ rfl)
            have hne1 : tn ≠ 1 := fun h1 => (by assumption : BitVec.ofNat 64 tn ≠ 1#64) (h1 ▸ rfl)
            have hge2 : 2 ≤ tn := by
              rcases tn with _ | _ | k
              · exact absurd rfl hne0
              · exact absurd rfl hne1
              · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
            exact bi_pack_limbs_multi_wp hCopy hwf hneg htnLeSrc
              (by have h := limbsVal_trimLenLoop srcXs n.toNat hnLe; rwa [htnEq, ← hvDef] at h)
              (by
                have h := trimLenLoop_nonzero srcXs n.toNat (htnEq ▸ Nat.pos_of_ne_zero hne0)
                rwa [htnEq] at h)
              hzDef htnDef hmax hfree hge2 htnToNat hm hQ

/-! ## 7. `bi_from_i64_wp` -/

theorem bi_from_i64_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec) :
    ∀ xs m Q X, biFromI64Spec xs m Q X → Func.wp Γ bi_from_i64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  dsimp only [Func.wp, bi_from_i64, bi_from_i64_body]
  sym =>
    fsteps_nogrp
    · tactic =>
        rw [← BitVec.toNat_add,
          show (4611686018427387904 : BitVec 64) = 0x4000000000000000#64 from rfl,
          show (9223372036854775808 : BitVec 64) = 0x8000000000000000#64 from rfl] at hc
        have hi := (bv64_inline_check x).mp hc; clear hc
        change Q ((x <<< 1#64) ||| 1#64, ()) m; rw [bv64_ofNat_lt_2_62_encode hi]
        exact hQ (encodeInline x.toInt) st m hwf (PoolState.Extends.refl st)
          (Nat.le_add_right _ _) (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm
    · tactic =>
        clear hc
        refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = x.toInt.natAbs) ?_ ?_
        · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨rfl, hmv⟩; dsimp only [Blocks.get_here]
          have ⟨hshr, _⟩ := bv64_sign_mag x
          have hneg : x >>> 63#64 = 0#64 ∨ x >>> 63#64 = 1#64 := by
            rw [hshr]; by_cases h : x.toInt < 0 <;> simp [h]
          refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val]
          refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, hneg, hfree,
            by fperm [BiPool.At] hm,
            fun res st' m' hwf' hExt hlen' hscr' hne' hden' hm' => ?_⟩
          have hzEq : (if x >>> 63#64 = 0#64 then
            (mv.toNat : Int) else -(mv.toNat : Int)) = x.toInt := by
            rw [hshr, hmv]; by_cases h : x.toInt < 0
            · simp only [h, ↓reduceIte, show (1#64 = 0#64) = False from d_true rfl]
              cases hxv : x.toInt with
              | ofNat _ => exact absurd (hxv ▸ h) (Int.not_lt.mpr (Int.natCast_nonneg _))
              | negSucc _ => rfl
            · simp only [h, ↓reduceIte]; exact Int.natAbs_of_nonneg (Int.not_lt.mp h)
          refine hQ res st' m' hwf' hExt hlen' hne' (hzEq ▸ hden') ?_
          unfold BiPool.At; rw [hExt.2.1, hscr']; fperm hm'
        · intro J hJ; have ⟨hshr, hmag⟩ := bv64_sign_mag x; sym =>
            fsteps
            · tactic =>
                have hneg : x.toInt < 0 := by
                  by_cases h : x.toInt < 0
                  · exact h
                  · rw [show x >>> (63 : Nat) = x >>> 63#64 from rfl, hshr] at hc
                    simp only [h, ↓reduceIte] at hc; exact absurd rfl hc
                exact ⟨rfl, by change (0#64 - x).toNat = _; simpa only [hneg,
                  ↓reduceIte] using hmag⟩
            · tactic =>
                have hnn : ¬ x.toInt < 0 := fun h => by
                  rw [show x >>> (63 : Nat) = x >>> 63#64 from rfl, hshr] at hc
                  simp only [h, ↓reduceIte] at hc; exact absurd hc (d_true rfl)
                exact ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

end

end LeanQbe.T.Std.BigNum.Proofs
