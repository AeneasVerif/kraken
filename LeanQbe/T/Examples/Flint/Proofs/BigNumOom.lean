/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Unbudgeted OOM-Tolerant WP Proofs & `bigNumOomSegCert` (`Flint/Proofs/BigNumOom.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for the `11` fallible functions of `Std.BigNum` under their unbudgeted (`st.Wf`-only) OOM
contracts (`Spec/BigNumOom.lean`), assembled with `Std.BigNum.Proofs.bigNumSegCert` via
`Spec.impl_or` into:
* `bigNumOomSegCert : SegCert [] bigNumMod.fns bigNumOomSpecs`
* `bigNumOomMod_ok : ModuleOk (Env.ofTable bigNumOomSpecs) bigNumMod`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat LeanQbe.T.Std.BigNum.Proofs LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## Private Shared Pool, Scratch, & Arithmetic Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem bv64_ofNat_tn {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem bv64_biMax_tn {n : Nat} (h : n < biMaxLimbs) : (BitVec.ofNat 64 n).toNat = n :=
  bv64_ofNat_tn (Nat.lt_trans h (d_true rfl))
private theorem nat_biMax_lt58 {n : Nat} (h : n < biMaxLimbs) : n < 2 ^ 58 :=
  Nat.lt_trans h (d_true rfl)
private theorem list_getD_eq_getElem {α : Type _} {xs : List α} {d : α} {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
private theorem list_dt_len {α : Type _} {xs : List α} {off n : Nat}
    (h : off + n ≤ xs.length) : ((xs.drop off).take n).length = n := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem list_drop_add_len {α : Type _} {xs : List α} {k : Nat} (h : k ≤ xs.length) :
    k + (xs.drop k).length = xs.length := by rw [List.length_drop]; exact Nat.add_sub_of_le h
private theorem int_natAbs_of_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr h))]
private theorem int_pos_of_ne_not_lt {z : Int} (hne : z ≠ 0) (hn : ¬ z < 0) : 0 < z :=
  Decidable.byContradiction fun h => hne (Int.le_antisymm (Int.not_lt.mp h) (Int.not_lt.mp hn))
private theorem ite_bv01 (p : Prop) [Decidable p] :
    (if p then (1#64 : BitVec 64) else 0#64) = 0#64 ∨
    (if p then (1#64 : BitVec 64) else 0#64) = 1#64 := by by_cases h : p <;> simp [h]
private theorem ite_nat01 (p : Prop) [Decidable p] :
    (if p then 1 else 0) = 0 ∨ (if p then 1 else 0) = 1 := by by_cases h : p <;> simp [h]
private theorem int_neg_lt_zero {z : Int} (h : 0 < z) : -z < 0 := by
  have := Int.neg_lt_neg h; rwa [Int.neg_zero] at this
private theorem nat_2m (a : Nat) : a + a = 2 * a := (Nat.two_mul a).symm
private theorem nat_3m (a : Nat) : 2 * a + a = 3 * a := (Nat.succ_mul 2 a).symm
private theorem nat_4m (a : Nat) : 3 * a + a = 4 * a := (Nat.succ_mul 3 a).symm
private theorem nat_dm1 (a b : Nat) : a + b + a = 2 * a + b := by rw [Nat.add_right_comm, nat_2m]
private theorem nat_dm2 (a b : Nat) : 2 * a + b + b = 2 * a + 2 * b := by rw [Nat.add_assoc, nat_2m]
private theorem nat_dm3 (a b : Nat) : 2 * a + 2 * b + (a + 1) = 3 * a + 2 * b + 1 := by
  rw [← Nat.add_assoc, Nat.add_right_comm (2 * a), nat_3m]
private theorem nat_dm4 (a b : Nat) : 3 * a + 2 * b + 1 + b = 3 * a + 3 * b + 1 := by
  rw [Nat.add_right_comm (3 * a + 2 * b), Nat.add_assoc (3 * a), nat_3m]
private theorem bv64_mul_tn {c a : Nat} (hc : c < 2 ^ 64) (ha : a < 2 ^ 64) (hca : c * a < 2 ^ 64) :
    (BitVec.ofNat 64 c * BitVec.ofNat 64 a).toNat = c * a := by
  rw [BitVec.toNat_mul, bv64_ofNat_tn hc, bv64_ofNat_tn ha, Nat.mod_eq_of_lt hca]
private theorem bv64_add_tn {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bi_oom_divmod_need_bv {na nb : Nat} (ha : na < biMaxLimbs) (hb : nb < biMaxLimbs) :
    (3#64 * BitVec.ofNat 64 na + 3#64 * BitVec.ofNat 64 nb + 1#64).toNat = 3 * na + 3 * nb + 1 := by
  have h3a : 3 * na < 2 ^ 58 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left ha (d_true rfl)) (d_true rfl)
  have h3b : 3 * nb < 2 ^ 58 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb (d_true rfl)) (d_true rfl)
  have hm3a : (3#64 * BitVec.ofNat 64 na).toNat = 3 * na :=
    bv64_mul_tn (d_true rfl) (Nat.lt_trans ha (d_true rfl)) (Nat.lt_trans h3a (d_true rfl))
  have hm3b : (3#64 * BitVec.ofNat 64 nb).toNat = 3 * nb :=
    bv64_mul_tn (d_true rfl) (Nat.lt_trans hb (d_true rfl)) (Nat.lt_trans h3b (d_true rfl))
  have hm3ab : (3#64 * BitVec.ofNat 64 na + 3#64 * BitVec.ofNat 64 nb).toNat = 3 * na + 3 * nb := by
    rw [bv64_add_tn (by rw [hm3a, hm3b]; exact Nat.lt_trans (Nat.add_lt_add h3a h3b) (d_true rfl)),
      hm3a, hm3b]
  rw [bv64_add_tn (by
    rw [hm3ab, show (1#64).toNat = 1 from rfl]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add h3a h3b) 1) (d_true rfl)), hm3ab]; rfl
private theorem isInlineInt_natAbs_le {z : Int} (h : isInlineInt z) : z.natAbs ≤ 2 ^ 62 := by
  by_cases hz : z < 0
  · exact Int.ofNat_le.mp (by rw [int_natAbs_of_neg hz]; exact Int.neg_le_of_neg_le h.1)
  · exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg (Int.not_lt.mp hz)]; exact Int.le_of_lt h.2)
private theorem list_take_append_drop_len {α : Type _} {xs ys : List α} {k n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) (hk : k ≤ n) :
    (xs.take k ++ ys.drop k).length = n := by
  rw [List.length_append, List.length_take_of_le (hx.symm ▸ hk), List.length_drop, hy,
    Nat.add_sub_of_le hk]
private theorem limbsVal_pos_of_top {xs : List (BitVec 64)} {k : Nat}
    (hk0 : 0 < k) (hle : k ≤ xs.length) (htop : xs[k - 1]! ≠ 0#64) :
    0 < limbsVal (xs.take k) := by
  have hk : k - 1 < xs.length := Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hle
  have heq : xs.take k = xs.take (k - 1 + 1) := by rw [Nat.sub_add_cancel hk0]
  rw [heq, limbsVal_take_succ hk]; rw [getElem!_pos xs (k - 1) hk] at htop
  exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (bv64_ne_zero_toNat_pos htop))

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem br_pack_at {st : PoolState} {pool out hn hd : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hdn : BigInt.Denotes st hn q.num)
    (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : ((cell64 out hn ⋆ cell64 (out + 8#64) hd) ⋆ (BiPool.At pool st ⋆ R)) m) :
    (BiPool.At pool st ⋆ BigRat.At st out q ⋆ R) m :=
  fperm% (sep_mono (P' := BigRat.At st out q) (fun _ h => ⟨hn, hd, h, hdn, hdd⟩) hm)

private theorem bi_oom_pool_free_bv {st : PoolState} (hwf : st.Wf) :
    (BitVec.ofNat 64 st.limbs.length - BitVec.ofNat 64 st.len).toNat = st.freeLimbs := by
  rcases hwf with ⟨hle, hlt, _⟩; unfold PoolState.freeLimbs
  have h1 := bv64_ofNat_tn (Nat.lt_trans hlt (d_true rfl))
  have h2 := bv64_ofNat_tn (Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt) (d_true rfl))
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h2]; exact hle), h1, h2]

private theorem bi_oom_bv64_hdr_sign_bit {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  have h1 := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hn (ite_nat01 _)).1
  change (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1#64) = _
  rw [h1]; by_cases hz : z < 0 <;> simp [hz]

private theorem bi_oom_bv64_hdr_limbs {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) >>> 1) = BitVec.ofNat 64 n :=
  (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hn (ite_nat01 _)).2

private theorem bi_oom_sign_bit_xor {z : Int} (hz : z ≠ 0) {flipB : BitVec 64}
    (hf : flipB = 0#64 ∨ flipB = 1#64) :
    let z' := if flipB = 0#64 then z else -z
    ((if z < 0 then 1#64 else 0#64) ^^^ flipB) = (if z' < 0 then 1#64 else 0#64) := by
  dsimp only; rcases hf with rfl | rfl
  · simp only [↓reduceIte]; by_cases h : z < 0 <;> simp [h]
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    by_cases h : z < 0
    · simp only [h, Int.not_lt.mpr (Int.le_of_lt (Int.neg_pos.mpr h)), ↓reduceIte]; decide
    · simp only [h, int_neg_lt_zero (int_pos_of_ne_not_lt hz h), ↓reduceIte]; decide

private theorem bi_oom_add_same_sign (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) = (if zb' < 0 then 1#64 else 0#64)) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs + zb'.natAbs : Nat) : Int)
      else -((za.natAbs + zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    rw [Int.natCast_add, int_natAbs_of_neg ha, int_natAbs_of_neg hb, Int.neg_add,
      Int.neg_neg, Int.neg_neg]
  · exact absurd hs (d_true rfl)
  · exact absurd hs (d_true rfl)
  · rw [Int.natCast_add, Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      Int.natAbs_of_nonneg (Int.not_lt.mp hb)]

private theorem bi_oom_add_opp_zero (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (heq : za.natAbs = zb'.natAbs) : za + zb' = 0 := by
  have heqI : (za.natAbs : Int) = (zb'.natAbs : Int) := congrArg Int.ofNat heq
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs
  · exact absurd rfl hs
  · rw [int_natAbs_of_neg ha, Int.natAbs_of_nonneg (Int.not_lt.mp hb)] at heqI
    rw [← heqI, Int.add_right_neg]
  · rw [Int.natAbs_of_nonneg (Int.not_lt.mp ha), int_natAbs_of_neg hb] at heqI
    rw [heqI, Int.add_left_neg]
  · exact absurd rfl hs

private theorem bi_oom_add_opp_gt (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hgt : zb'.natAbs < za.natAbs) :
    (if (if za < 0 then 1#64 else 0#64) = 0#64 then
        ((za.natAbs - zb'.natAbs : Nat) : Int)
      else -((za.natAbs - zb'.natAbs : Nat) : Int)) = za + zb' := by
  by_cases ha : za < 0 <;> by_cases hb : zb' < 0 <;> simp only [ha, hb, ↓reduceIte] at hs ⊢
  · exact absurd rfl hs
  · simp only [show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte]
    rw [Int.ofNat_sub (Nat.le_of_lt hgt), int_natAbs_of_neg ha,
      Int.natAbs_of_nonneg (Int.not_lt.mp hb), Int.sub_eq_add_neg, Int.neg_add,
      Int.neg_neg, Int.neg_neg]
  · rw [Int.ofNat_sub (Nat.le_of_lt hgt), Int.natAbs_of_nonneg (Int.not_lt.mp ha),
      int_natAbs_of_neg hb, Int.sub_eq_add_neg, Int.neg_neg]
  · exact absurd rfl hs

private theorem bi_oom_add_opp_lt (za zb' : Int)
    (hs : (if za < 0 then 1#64 else 0#64) ≠ (if zb' < 0 then 1#64 else 0#64))
    (hlt : za.natAbs < zb'.natAbs) :
    (if (if zb' < 0 then 1#64 else 0#64) = 0#64 then
        ((zb'.natAbs - za.natAbs : Nat) : Int)
      else -((zb'.natAbs - za.natAbs : Nat) : Int)) = za + zb' := by
  rw [Int.add_comm]; exact bi_oom_add_opp_gt zb' za hs.symm hlt

private theorem bi_oom_mul_sign_mag {za zb : Int} (ha0 : za ≠ 0) (hb0 : zb ≠ 0) :
    let rneg := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (rneg = 0#64 ∨ rneg = 1#64) ∧
    rneg = (if za * zb < 0 then 1#64 else 0#64) ∧
    (if rneg = 0#64 then ((za.natAbs * zb.natAbs : Nat) : Int)
     else -((za.natAbs * zb.natAbs : Nat) : Int)) = za * zb := by
  dsimp only
  have hcast : ((za.natAbs * zb.natAbs : Nat) : Int) = (za.natAbs : Int) * (zb.natAbs : Int) :=
    Int.natCast_mul _ _
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · have hm : ¬ za * zb < 0 := Int.not_lt.mpr (Int.le_of_lt (by
      have := Int.mul_pos (Int.neg_pos.mpr ha) (Int.neg_pos.mpr hb); rwa [Int.neg_mul_neg] at this))
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, int_natAbs_of_neg ha, int_natAbs_of_neg hb, Int.neg_mul_neg]
    simp only [hm, ↓reduceIte, hmul]; exact ⟨Or.inl (d_true rfl), d_true rfl, rfl⟩
  · have hm : za * zb < 0 := by
      have := Int.mul_pos (Int.neg_pos.mpr ha) (int_pos_of_ne_not_lt hb0 hb)
      rw [Int.neg_mul] at this; have h := int_neg_lt_zero this; rwa [Int.neg_neg] at h
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, int_natAbs_of_neg ha, Int.natAbs_of_nonneg (Int.not_lt.mp hb),
        Int.neg_mul, Int.neg_neg]
    rw [show (1#64 ^^^ 0#64) = 1#64 by decide]; simp only [hm, ↓reduceIte]
    exact ⟨Or.inr trivial, trivial, by simpa [show (1#64 = 0#64) = False by decide] using hmul⟩
  · have hm : za * zb < 0 := by
      have := Int.mul_pos (int_pos_of_ne_not_lt ha0 ha) (Int.neg_pos.mpr hb)
      rw [Int.mul_neg] at this; have h := int_neg_lt_zero this; rwa [Int.neg_neg] at h
    have hmul : -((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, Int.natAbs_of_nonneg (Int.not_lt.mp ha), int_natAbs_of_neg hb,
        Int.mul_neg, Int.neg_neg]
    rw [show (0#64 ^^^ 1#64) = 1#64 by decide]; simp only [hm, ↓reduceIte]
    exact ⟨Or.inr trivial, trivial, by simpa [show (1#64 = 0#64) = False by decide] using hmul⟩
  · have hm : ¬ za * zb < 0 := Int.not_lt.mpr (Int.le_of_lt
      (Int.mul_pos (int_pos_of_ne_not_lt ha0 ha) (int_pos_of_ne_not_lt hb0 hb)))
    have hmul : ((za.natAbs * zb.natAbs : Nat) : Int) = za * zb := by
      rw [hcast, Int.natAbs_of_nonneg (Int.not_lt.mp ha), Int.natAbs_of_nonneg (Int.not_lt.mp hb)]
    simp only [hm, ↓reduceIte, hmul]; exact ⟨Or.inl rfl, rfl, rfl⟩

private theorem bi_oom_qneg_bit (za zb : Int) :
    let qn := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (qn = 0#64 ∨ qn = 1#64) ∧
    ∀ m : Nat, (if qn = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)) := by
  dsimp only
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte] <;>
    exact ⟨by decide, fun _ => by
      simp only [show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 by decide,
        show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 by decide,
        show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 by decide,
        show (0#64 ^^^ 0#64 : BitVec 64) = 0#64 by decide,
        show ((1#64 : BitVec 64) = 0#64) = False by decide,
        show (True ≠ True) = False by decide, show (True ≠ False) = True by decide,
        show (False ≠ True) = True by decide, show (False ≠ False) = False by decide,
        ↓reduceIte]⟩

private theorem bi_oom_inline_mag_join {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {z : Int}
    (hneg : encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64)
    (hmag : (if z < 0 then 0#64 - (encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit)
      else encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit).toNat = z.natAbs) :
    ∀ (J : Cont [i64]),
      (∀ (xs : Tup Val [i64]) (m_1 : Mem 64), m_1 = m ∧ xs.fst.toNat = z.natAbs → J xs m_1) →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
            (Arg.var (encodeInline z >>> 63#64), Arg.imm 0, PUnit.unit)) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.sub (Ty.bits 64))
                (Arg.imm 0, Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
                  PUnit.unit)) fun p =>
              Expr.jump J (Arg.var p.fst, PUnit.unit))
            (Expr.jump J (Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
              PUnit.unit))) m := by
  intro J hJ
  sym =>
    fsteps
    · ftactic =>
        have hne0 : ¬ encodeInline z >>> 63#64 = 0#64 := by assumption
        have hlt : z < 0 := by
          by_cases h : z < 0
          · exact h
          · rw [hneg] at hne0; simp only [h, ↓reduceIte] at hne0; exact False.elim (hne0 trivial)
        exact ⟨rfl, by change (0#64 - _).toNat = _; simpa only [hlt, ↓reduceIte] using hmag⟩
    · ftactic =>
        have heq0 : encodeInline z >>> 63#64 = 0#64 := by assumption
        have hnn : ¬ z < 0 := fun h => by
          rw [hneg] at heq0; simp only [h, ↓reduceIte] at heq0; exact absurd heq0 (by decide)
        exact ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

private theorem bi_oom_pack_join4 {Γ : Env}
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec)
    {pool neg : BitVec 64} {st : PoolState} {resZ : Int}
    {aBuf bBuf outBuf s4 : List (BitVec 64)} {na nb outLen tn : Nat}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (haLen : aBuf.length = na) (hbLen : bBuf.length = nb) (houtLen : outBuf.length = outLen)
    (hs4Len : na + nb + outLen + s4.length = st.scratch.length)
    (htnLe : tn ≤ outLen) (htnLt64 : tn < 2 ^ 64)
    (houtVal : limbsVal (outBuf.take tn) = resZ.natAbs)
    (hsign : (if neg = 0#64 then (resZ.natAbs : Int) else -(resZ.natAbs : Int)) = resZ)
    (hm4 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) outBuf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + outLen))) s4 ⋆ R) m4)
    (hQ : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res resZ) → (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (Arg.var pool, Arg.var neg,
          Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))),
          Arg.var (BitVec.ofNat 64 tn), ()) fun p =>
        Expr.ret (Arg.var p.fst, ())) m4 := by
  have htnToNat : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, outBuf,
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + outLen))) s4 ⋆ R,
    hwf, hneg, by rw [htnToNat, houtLen]; exact htnLe, fperm% hm4, ?_⟩
  dsimp only; intro res st' m' hwf' hExt hscrEq hres hm'
  rw [htnToNat, houtVal, hsign] at hres; let scr' := aBuf ++ bBuf ++ outBuf ++ s4
  have hscr'Len : scr'.length = st.scratch.length := by
    simp only [scr', List.length_append, haLen, hbLen, houtLen]; exact hs4Len
  let st'' : PoolState := { st' with scratch := scr' }
  have hwf'' : st''.Wf := ⟨hwf'.1, hwf'.2.1, by dsimp [st'']; rw [hscr'Len]; exact hwf.2.2⟩
  have hExt'' : st.Extends st'' :=
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp [st'']; exact hscr'Len, hExt.2.2.2.2.1,
      hExt.2.2.2.2.2⟩
  have hres'' : res = 0#64 ∨ BigInt.Denotes st'' res resZ := by
    rcases hres with rfl | hd
    · exact Or.inl rfl
    · right; exact BigInt.Denotes.mono
        ⟨rfl, rfl, rfl, by simp only [st'', hscr'Len], Nat.le_refl _, rfl⟩ hd
  fsteps_straight; refine hQ res st'' m' hwf'' hExt'' hres'' ?_
  unfold BiPool.At; unfold BiPool.LimbsAt at hm' ⊢; dsimp only [st'']; rw [hExt.2.1, hscr'Len]
  have hjn := array64_join4 st.scratchPtr aBuf bBuf outBuf s4 na nb outLen haLen hbLen houtLen
  have hsc_eq : st'.scratch.length = st.scratch.length := hExt.2.2.2.1; rw [hsc_eq, hExt.2.1] at hm'
  rw [← hjn]; fperm hm'

private theorem array64_split5_oom (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 : Nat)
    (hk : k1 + k2 + k3 + k4 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         (xs.drop (k1 + k2 + k3 + k4))) := by
  rw [array64_split4 a xs k1 k2 k3 (Nat.le_trans (Nat.le_add_right _ k4) hk)]
  have hk4 : k4 ≤ (xs.drop (k1 + k2 + k3)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)))
    (xs.drop (k1 + k2 + k3)) k4 hk4, ptr_add_nat_bn, List.drop_drop, ← Nat.mul_add]
  simp only [← sep_assoc]

private theorem array64_join5_oom (a : BitVec 64) (s1 s2 s3 s4 s5 : List (BitVec 64))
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

private theorem array64_split7_oom (a : BitVec 64) (xs : List (BitVec 64))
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
  rw [array64_split6 a xs k1 k2 k3 k4 k5 (Nat.le_trans (Nat.le_add_right _ k6) hk)]
  have hk6 : k6 ≤ (xs.drop (k1 + k2 + k3 + k4 + k5)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
    (xs.drop (k1 + k2 + k3 + k4 + k5)) k6 hk6, ptr_add_nat_bn, List.drop_drop, ← Nat.mul_add]
  simp only [← sep_assoc]

private theorem array64_join7_oom (a : BitVec 64) (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64))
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

private theorem bi_oom_trimLenLoop_eq (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) := by
  have hle : trimLenLoop xs n ≤ xs.length := Nat.le_trans (trimLenLoop_le xs n) hn
  have hval : limbsVal (xs.take (trimLenLoop xs n)) = limbsVal (xs.take n) :=
    limbsVal_trimLenLoop xs n hn
  cases htn : trimLenLoop xs n with
  | zero =>
    rw [(trimLenLoop_eq_zero_iff xs n hn).mp htn]; rfl
  | succ k =>
    have hpos : 0 < trimLenLoop xs n := htn ▸ Nat.succ_pos k
    have hlast := getLast_take_ne_zero xs n hpos hn; rw [htn] at hlast hle hval
    have hlen : (xs.take (k + 1)).length = k + 1 := List.length_take_of_le hle
    have hne : xs.take (k + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hlb : 2 ^ (64 * k) ≤ limbsVal (xs.take (k + 1)) := by
      rw [list_getLast!_eq_getLast _ hne] at hlast
      simpa [hlen] using limbsVal_ge_pow_of_nonzero_last hne hlast
    have hub : limbsVal (xs.take (k + 1)) < 2 ^ (64 * (k + 1)) := limbsVal_take_lt_pow xs (k + 1)
    rw [← hval]
    have hnev : limbsVal (xs.take (k + 1)) ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlb)
    unfold limbLenNat; simp only [hnev, ↓reduceIte]; have h1 := (Nat.le_log2 hnev).mpr hlb
    have h2 := (Nat.log2_lt hnev).mpr hub
    have hdiv : Nat.log2 (limbsVal (xs.take (k + 1))) / 64 = k :=
      Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (d_true rfl)).mpr
        (Nat.mul_comm 64 _ ▸ h2)))
        ((Nat.le_div_iff_mul_le (d_true rfl)).mpr (Nat.mul_comm 64 _ ▸ h1))
    rw [hdiv]

private theorem bi_oom_biLimbs_eq_two {z : Int} {lo hi : BitVec 64}
    (hhi : hi ≠ 0#64) (hmag : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    ¬ isInlineInt z ∧ biLimbs z = 2 := by
  have hhiPos : 1 ≤ hi.toNat := bv64_ne_zero_toNat_pos hhi
  have hge : 2 ^ 64 ≤ z.natAbs := hmag ▸ Nat.le_trans
    (Nat.le_mul_of_pos_right (2 ^ 64) hhiPos) (Nat.le_add_left _ _)
  have hlt : z.natAbs < 2 ^ 128 := by
    have h1 : 2 ^ 64 * hi.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hi.isLt)
    have h2 := Nat.add_lt_add_of_lt_of_le lo.isLt h1
    rw [hmag, Nat.add_comm] at h2; exact Nat.lt_of_lt_of_eq h2 (d_true rfl)
  refine ⟨fun hiInl => ?_, ?_⟩
  · unfold isInlineInt at hiInl
    have habs : (z.natAbs : Int) ≤ (2 ^ 62 : Int) := by
      by_cases hz : 0 ≤ z
      · rw [Int.natAbs_of_nonneg hz]; exact Int.le_of_lt hiInl.2
      · rw [int_natAbs_of_neg (Int.not_le.mp hz)]
        have := Int.neg_le_neg hiInl.1; rwa [Int.neg_neg] at this
    exact Nat.not_lt.mpr hge (Nat.lt_of_le_of_lt (Int.ofNat_le.mp habs) (d_true rfl))
  · unfold biLimbs limbLenNat
    have hnz : z.natAbs ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) hge)
    simp only [hnz, ↓reduceIte]
    have h1 := (Nat.le_log2 hnz).mpr hge; have h2 := (Nat.log2_lt hnz).mpr hlt
    have hdiv : Nat.log2 z.natAbs / 64 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (d_true rfl)).mpr h2))
        ((Nat.le_div_iff_mul_le (d_true rfl)).mpr h1)
    rw [hdiv]

private theorem bi_oom_mul_inline_2limb_denotes {st : PoolState} {rneg lo hi : BitVec 64} {z : Int}
    (hwf : st.Wf) (hfree : 3 ≤ st.limbs.length - st.len)
    (hrBit : rneg = 0#64 ∨ rneg = 1#64) (hrSgn : rneg = if z < 0 then 1#64 else 0#64)
    (hhiNe : hi ≠ 0#64) (hmulEq : lo.toNat + 2 ^ 64 * hi.toNat = z.natAbs) :
    let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
    let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
    let res := (BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)
    st'.Wf ∧ st.Extends st' ∧ res ≠ 0#64 ∧ BigInt.Denotes st' res z := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2; dsimp only
  let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set (st.len + 1) lo).set (st.len + 2) hi
  let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
  have hL : limbs'.length = st.limbs.length := by simp only [limbs', List.length_set]
  have hlen3 : st.len + 3 ≤ st.limbs.length := Nat.add_comm 3 _ ▸ Nat.add_le_of_le_sub hwf1 hfree
  have hlen0Lt : st.len < st.limbs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) hlen3
  have hlen1Lt : st.len + 1 < st.limbs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) hlen3
  have hlen2Lt : st.len + 2 < st.limbs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) hlen3
  have hExt : st.Extends st' := ⟨rfl, rfl, hL, rfl, Nat.le_add_right _ 3, by
    dsimp only [st', limbs']
    rw [pool_set_extends_take (Nat.le_add_right _ 2), pool_set_extends_take (Nat.le_succ _),
      pool_set_extends_take (Nat.le_refl _)]⟩
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3) hlen3) hwf2)
  have ⟨hni, hlim2⟩ := bi_oom_biLimbs_eq_two hhiNe hmulEq
  have hg : limbs'[st.len]'(hL ▸ hlen0Lt) = 4#64 ||| rneg := by
    simp only [limbs']
    rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (d_true rfl : 0 < 2))),
      List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem_set_self]
  have hg1 : limbs'[st.len + 1]'(hL ▸ hlen1Lt) = lo := by
    simp only [limbs']
    rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (d_true rfl : 1 < 2) _)),
      List.getElem_set_self]
  have hg2 : limbs'[st.len + 2]'(hL ▸ hlen2Lt) = hi := by simp only [limbs', List.getElem_set_self]
  have hsl : (limbs'.drop (st.len + 1)).take 2 = [lo, hi] := by
    apply List.ext_getElem
    · rw [list_dt_len (by rw [hL, Nat.add_assoc]; exact hlen3)]; rfl
    · intro i h1 _; rw [List.getElem_take, List.getElem_drop]
      rcases i with _ | _ | i
      · exact hg1
      · simpa only [Nat.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using hg2
      · rw [list_dt_len (by rw [hL, Nat.add_assoc]; exact hlen3)] at h1
        exact absurd h1 (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i))))
  have h4 : (4#64 ||| rneg) = BitVec.ofNat 64 (4 + rneg.toNat) := by
    rcases hrBit with rfl | rfl <;> decide
  refine ⟨⟨hL.symm ▸ hlen3, hL.symm ▸ hwf2, hwf3⟩, hExt, hresNe,
    Or.inr ⟨hni, hresNe, hresEv,
      by dsimp only [st']; rw [hresIdx, hlim2, Nat.add_assoc]; exact Nat.le_refl _,
      by rw [hlim2]; exact d_true rfl, by rw [hlim2]; exact d_true rfl,
      by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩⟩
  · dsimp only [st']; rw [hresIdx, hlim2, list_getD_eq_getElem (hL ▸ hlen0Lt)]
    rw [hg, h4, hrSgn]; by_cases h : z < 0 <;> simp only [h, ↓reduceIte] <;> decide
  · dsimp only [st']; rw [hresIdx, hlim2, hsl, limbsVal, limbsVal, limbsVal,
      Nat.mul_zero, Nat.add_zero]; exact hmulEq
  · dsimp only [st']; rw [hresIdx, hlim2, list_getD_eq_getElem (hL ▸ hlen2Lt), hg2]; exact hhiNe

/-! ## 1. `bi_from_mag1_oom_wp`, `bi_pack_limbs_oom_wp`, `bi_from_i64_oom_wp`, `bi_neg_oom_wp` -/

public section

theorem bi_from_mag1_oom_wp (Γ : Env) :
    ∀ xs m Q X, biFromMag1OomSpec xs m Q X → Func.wp Γ bi_from_mag1.body xs m Q X := by
  rintro ⟨pool, neg, mag, ⟨⟩⟩ m Q X ⟨st, R, hwf, hneg, hm, hQ⟩
  by_cases hfree : 2 ≤ st.freeLimbs
  · exact bi_from_mag1_wp Γ _ m Q X ⟨st, R, hwf, hneg, hfree, hm,
      fun res st' m' hwf' hExt _ hscr _ hden hm' =>
        hQ res st' m' hwf' hExt hscr (Or.inr hden) hm'⟩
  · dsimp only [Func.wp, bi_from_mag1, bi_from_mag1_body]
    have hoom : Q (0#64, ()) m := hQ 0#64 st m hwf (PoolState.Extends.refl st) rfl (Or.inl rfl) hm
    have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hfr := bi_oom_pool_free_bv hwf
    fbranch hmag0 hmagNz
    · have hz0 : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) = 0 := by
        subst hmag0; by_cases h : neg = 0#64 <;> simp [h]
      fsteps_straight; rw [hz0] at hQ
      exact hQ 1#64 st m hwf (PoolState.Extends.refl st) rfl
        (Or.inr (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) hm
    · refine wp_join0_same True ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]; unfold BiPool.LimbsAt at hm
        have hldL : loadVal m i64 (pool + 8#64) = some (BitVec.ofNat 64 st.len) :=
          loadVal_cell64 (fperm% hm)
        have hldC : loadVal m i64 (pool + 16#64) = some (BitVec.ofNat 64 st.limbs.length) :=
          loadVal_cell64 (fperm% hm)
        fsteps_straight; refine wp_ld hldL ?_; fsteps_straight; refine wp_ld hldC ?_
        fbranch hlt2 hge2
        · exact hoom
        · rw [hfr, show (2 : BitVec 64).toNat = 2 from rfl] at hge2; exact False.elim (hfree hge2)
      · intro J hJ
        fbranch hneg0 hnegNz
        · fbranch hlt hge
          · rw [show (4611686018427387904 : BitVec 64).toNat = 4611686018427387904 from rfl] at hlt
            have hi : isInlineInt (mag.toNat : Int) :=
              ⟨Int.le_trans (d_true rfl) (Int.natCast_nonneg _), Int.ofNat_lt.mpr hlt⟩
            have henc : (mag <<< 1#64) ||| 1#64 = encodeInline (mag.toNat : Int) := by
              rw [encodeInline_of_nonneg hlt, show BitVec.ofNat 64 mag.toNat = mag from by simp]
            fsteps_straight; change Q ((mag <<< 1#64) ||| 1#64, ()) m; rw [henc]
            rw [show (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
              (mag.toNat : Int) by simp [hneg0]] at hQ
            exact hQ (encodeInline (mag.toNat : Int)) st m hwf (PoolState.Extends.refl st) rfl
              (Or.inr (Or.inl ⟨hi, rfl⟩)) hm
          · fsteps_straight; exact hJ trivial
        · have hneg1 : neg = 1#64 := hneg.resolve_left hnegNz
          fbranch hle hgt
          · rw [show (4611686018427387904 : BitVec 64).toNat = 4611686018427387904 from rfl] at hle
            have hpos : 0 < mag.toNat := bv64_ne_zero_toNat_pos hmagNz
            have hi : isInlineInt (-(mag.toNat : Int)) :=
              ⟨Int.neg_le_neg (Int.ofNat_le.mpr hle),
                Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (d_true rfl)⟩
            have henc : ((0#64 - mag) <<< 1#64) ||| 1#64 = encodeInline (-(mag.toNat : Int)) := by
              rw [encodeInline_of_neg hpos hle, show BitVec.ofNat 64 mag.toNat = mag from by simp]
            fsteps_straight; change Q (((0#64 - mag) <<< 1#64) ||| 1#64, ()) m; rw [henc]
            have hz : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
                -(mag.toNat : Int) := by simp [hneg1]
            rw [hz] at hQ
            exact hQ (encodeInline (-(mag.toNat : Int))) st m hwf (PoolState.Extends.refl st) rfl
              (Or.inr (Or.inl ⟨hi, rfl⟩)) hm
          · fsteps_straight; exact hJ trivial

theorem bi_pack_limbs_oom_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biPackLimbsOomSpec xs m Q X → Func.wp Γ bi_pack_limbs.body xs m Q X := by
  rintro ⟨pool, neg, src, n, ⟨⟩⟩ m Q X ⟨st, srcXs, R, hwf, hneg, hnLe, hm, hQ⟩
  let v := limbsVal (srcXs.take n.toNat)
  let z : Int := if neg = 0#64 then (v : Int) else -(v : Int)
  by_cases hok : biLimbs z < biMaxLimbs ∧ biLimbs z + 1 ≤ st.freeLimbs
  · exact bi_pack_limbs_wp Γ hTrim hMag1 hCopy _ m Q X
      ⟨st, srcXs, R, hwf, hneg, hnLe, hok.1, hok.2, hm,
        fun res st' m' hwf' hExt _ hscr _ hden hm' =>
          hQ res st' m' hwf' hExt hscr (Or.inr hden) hm'⟩
  · have hnatAbs : z.natAbs = v := by
      rcases hneg with rfl | rfl <;>
        simp only [z, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg,
          show ¬ (1#64 : BitVec 64) = 0#64 by decide]
    have htnEq : trimLenLoop srcXs n.toNat = biLimbs z := by
      unfold biLimbs; rw [hnatAbs]; exact bi_oom_trimLenLoop_eq srcXs n.toNat hnLe
    have htnLeN : biLimbs z ≤ n.toNat := by rw [← htnEq]; exact trimLenLoop_le srcXs n.toNat
    have htnLt64 : biLimbs z < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
    have htnToNat : (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
    dsimp only [Func.wp, bi_pack_limbs, bi_pack_limbs_body]
    refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
    refine ⟨srcXs, BiPool.LimbsAt pool st ⋆ R, hnLe, fperm% hm, ?_⟩
    rw [htnEq]; fbranch hbz0 hbzNe0
    · have h0 : biLimbs z = 0 := by have := congrArg BitVec.toNat hbz0; rwa [htnToNat] at this
      have hv0 : v = 0 := (trimLenLoop_eq_zero_iff srcXs n.toNat hnLe).mp (by rw [htnEq, h0])
      have hz0 : z = 0 := by
        rcases hneg with rfl | rfl <;>
          simp only [z, hv0, ↓reduceIte, Int.natCast_zero, Int.neg_zero,
            show ¬ (1#64 : BitVec 64) = 0#64 by decide]
      fsteps_straight; rw [show limbsVal (srcXs.take n.toNat) = 0 from hv0] at hQ
      simp only [Int.natCast_zero, Int.neg_zero, ite_self] at hQ
      exact hQ 1#64 st m hwf (PoolState.Extends.refl st) rfl
        (Or.inr (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) hm
    · fbranch hbz1 hbzNe1
      · have h1 : biLimbs z = 1 := by have := congrArg BitVec.toNat hbz1; rwa [htnToNat] at this
        have hsrcPos : 0 < srcXs.length :=
          Nat.lt_of_lt_of_le (h1 ▸ Nat.zero_lt_one) (Nat.le_trans htnLeN hnLe)
        have hvEq : v = (srcXs[0]'hsrcPos).toNat := by
          have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe; rw [htnEq, h1] at htv
          rcases srcXs with _ | ⟨x0, rest⟩
          · simp at hsrcPos
          · simp only [List.take_succ_cons, List.take_zero, limbsVal_singleton] at htv
            exact htv.symm
        have hld0 : loadVal m i64 (src + (0 : BitVec 64) * 8) = some (srcXs[0]'hsrcPos) := by
          have h := loadVal_array64 (i := 0) hsrcPos (fperm% hm : (array64 src srcXs ⋆ _) m)
          simpa [show (0 : BitVec 64) * 8 = 0#64 from rfl] using h
        fsteps_straight; refine wp_ld hld0 ?_
        refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val]
        refine ⟨st, array64 src srcXs ⋆ R, hwf, hneg, fperm% hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hscr hres hm'; fsteps_straight
        rw [← hvEq] at hres; exact hQ res st' m' hwf' hExt hscr hres (fperm% hm')
      · have hldL : loadVal m i64 (pool + 8#64) = some (BitVec.ofNat 64 st.len) := by
          unfold BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
        have hldC : loadVal m i64 (pool + 16#64) = some (BitVec.ofNat 64 st.limbs.length) := by
          unfold BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
        have hfr := bi_oom_pool_free_bv hwf
        have hoom : Q (0#64, ()) m :=
          hQ 0#64 st m hwf (PoolState.Extends.refl st) rfl (Or.inl rfl) hm
        fsteps_straight; refine wp_ld hldL ?_
        fbranch hgeMax hltMax
        · exact hoom
        · have hltM : biLimbs z < biMaxLimbs := by
            unfold biMaxLimbs; rw [htnToNat] at hltMax; simpa using hltMax
          have hnotFree : ¬ biLimbs z + 1 ≤ st.freeLimbs := fun hf => hok ⟨hltM, hf⟩
          fsteps_straight; refine wp_ld hldC ?_
          fbranch hltNeed hgeNeed
          · exact hoom
          · exfalso
            have hneed : (BitVec.ofNat 64 (biLimbs z) + 1#64).toNat = biLimbs z + 1 := by
              rw [← BitVec.ofNat_add, bv64_ofNat_tn (Nat.lt_trans (Nat.add_lt_add_right hltM 1)
                (d_true rfl))]
            rw [show (1 : BitVec 64) = 1#64 from rfl, hfr, hneed] at hgeNeed; exact hnotFree hgeNeed

theorem bi_from_i64_oom_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec) :
    ∀ xs m Q X, biFromI64OomSpec xs m Q X → Func.wp Γ bi_from_i64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  by_cases hfree : 2 ≤ st.freeLimbs
  · exact bi_from_i64_wp Γ hMag1 _ m Q X ⟨st, R, hwf, hfree, hm,
      fun res st' m' hwf' hExt _ _ hden hm' => hQ res st' m' hwf' hExt (Or.inr hden) hm'⟩
  · dsimp only [Func.wp, bi_from_i64, bi_from_i64_body]
    fbranch h1 hge
    · have hi : isInlineInt x.toInt := (bv64_inline_check x).mp h1
      have henc := bv64_ofNat_lt_2_62_encode hi
      fsteps_straight; change Q ((x <<< 1#64) ||| 1#64, ()) m; rw [henc]
      exact hQ (encodeInline x.toInt) st m hwf (PoolState.Extends.refl st)
        (Or.inr (Or.inl ⟨hi, rfl⟩)) hm
    · refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = x.toInt.natAbs) ?_ ?_
      · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨rfl, hmv⟩; dsimp only [Blocks.get_here]
        have ⟨hshr, _⟩ := bv64_sign_mag x
        have hneg : x >>> 63#64 = 0#64 ∨ x >>> 63#64 = 1#64 := hshr ▸ ite_bv01 _
        refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val]
        unfold BiPool.At at hm
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, hneg, fperm% hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hscr hres hm'; fsteps_straight
        have hzEq : (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) =
            x.toInt := by
          rw [hshr, hmv]
          by_cases h : x.toInt < 0
          · simp only [h, ↓reduceIte, show (1#64 = 0#64) = False from d_true rfl]
            rw [int_natAbs_of_neg h, Int.neg_neg]
          · simp only [h, ↓reduceIte, Int.natAbs_of_nonneg (Int.not_lt.mp h)]
        change res = 0#64 ∨ BigInt.Denotes st' res
          (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) at hres
        rw [hzEq] at hres; refine hQ res st' m' hwf' hExt hres ?_
        unfold BiPool.At; rw [hExt.2.1, hscr]; fperm hm'
      · intro J hJ; have ⟨hshr, hmag⟩ := bv64_sign_mag x
        fbranch hne h0
        · have hneg : x.toInt < 0 := by
            by_cases h : x.toInt < 0
            · exact h
            · dsimp only [lift2, Arg.val] at hne
              rw [show (BitVec.toNat (63 : BitVec 64) % 64) = 63 by decide,
                show x >>> 63 = x >>> 63#64 from rfl, hshr] at hne
              simp only [h, ↓reduceIte] at hne; exact absurd rfl hne
          fsteps_straight; exact hJ _ _ ⟨rfl, by
            change (0#64 - x).toNat = _; simpa only [hneg, ↓reduceIte] using hmag⟩
        · have hnn : ¬ x.toInt < 0 := fun h => by
            dsimp only [lift2, Arg.val] at h0
            rw [show (BitVec.toNat (63 : BitVec 64) % 64) = 63 by decide,
              show x >>> 63 = x >>> 63#64 from rfl, hshr] at h0
            simp only [h, ↓reduceIte] at h0; exact absurd h0 (by decide)
          fsteps_straight; exact hJ _ _ ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

theorem bi_neg_oom_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biNegOomSpec xs m Q X → Func.wp Γ bi_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, za, R, hwf, hden, hm, hQ⟩
  by_cases hfree : biLimbs za + 1 ≤ st.freeLimbs
  · exact bi_neg_wp Γ hMag1 hCopy _ m Q X ⟨st, za, R, hwf, hden, hfree, hm,
      fun res st' m' hwf' hExt _ _ hden' hm' => hQ res st' m' hwf' hExt (Or.inr hden') hm'⟩
  · have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hfr := bi_oom_pool_free_bv hwf
    have hoom : Q (0#64, ()) m := hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
    dsimp only [Func.wp, bi_neg, bi_neg_body]
    fbranch haOdd haEv
    · have hi : isInlineInt za := (BigInt.Denotes.inline_iff hden).mp haOdd
      rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
      · fbranch hmin hnotMin
        · have hzaMin : za = -4611686018427387904 := by
            have h1 : encodeInline za = encodeInline (-4611686018427387904) := by
              rw [encodeInline_min]; exact hmin
            exact encodeInline_inj hi ⟨Int.le_refl _, d_true rfl⟩ h1
          refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val]
          unfold BiPool.At at hm
          refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl, fperm% hm, ?_⟩
          dsimp only; intro res st' m' hwf' hExt hscr hres hm'; fsteps_straight
          have hzEq : (if (0#64 : BitVec 64) = 0#64 then
              ((4611686018427387904 : BitVec 64).toNat : Int)
              else -((4611686018427387904 : BitVec 64).toNat : Int)) = -za := by
            rw [hzaMin]; rfl
          rw [show (0 : BitVec 64) = 0#64 from rfl, hzEq] at hres
          refine hQ res st' m' hwf' hExt hres ?_
          unfold BiPool.At; rw [hExt.2.1, hscr]; fperm hm'
        · have hneMin : za ≠ -4611686018427387904 := fun h =>
            hnotMin (by rw [h]; exact encodeInline_min)
          have hniNeg : isInlineInt (-za) := by
            unfold isInlineInt at hi ⊢
            refine ⟨Int.le_trans (d_true rfl) (Int.neg_le_neg (Int.le_of_lt hi.2)), ?_⟩
            have hlt : -4611686018427387904 < za := Decidable.byContradiction fun h =>
              hneMin (Int.le_antisymm (Int.not_lt.mp h) hi.1)
            have := Int.neg_lt_neg hlt; rwa [Int.neg_neg] at this
          fsteps_straight; change Q (2#64 - encodeInline za, ()) m; rw [encodeInline_neg hi hneMin]
          exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st)
            (Or.inr (Or.inl ⟨hniNeg, rfl⟩)) hm
      · exact absurd hi hni
    · rcases hden with ⟨hi, rfl⟩ | ⟨hni, _, _, hlen, hn1, hnm, hbv, hhdr, hval, _⟩
      · rw [show (1 : BitVec 64) = 1#64 from rfl, encodeInline_and1] at haEv
        exact absurd haEv (d_true rfl)
      · let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs za
        have hlenL : idx + 1 + n ≤ st.limbs.length := Nat.le_trans hlen hwf1
        have hidx1Lt : idx + 1 < 2 ^ 58 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ n) hlenL) hwf2
        have ⟨hidxBv, hidxTN⟩ := bv64_idx_of_handle (idx := idx) (Nat.lt_of_succ_lt hidx1Lt) hbv
        have ⟨hdecSgn, hdecLen⟩ :=
          bv64_hdr_decode (neg := if za < 0 then 1 else 0) hnm (ite_nat01 _)
        have hm0 := hm; unfold BiPool.At BiPool.LimbsAt at hm
        have hldPtr : loadVal m i64 pool = some st.limbsPtr := loadVal_cell64 (fperm% hm)
        have hidxLt : idx < st.limbs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.le_trans (Nat.le_add_right _ n) hlenL)
        have hldHdr : loadVal m i64 (st.limbsPtr + ((a >>> 1#64) - 1#64) * 8#64) =
            some (BitVec.ofNat 64 (2 * n + if za < 0 then 1 else 0)) := by
          rw [show (a >>> 1#64) = (a >>> (1 : Nat)) from rfl, hidxBv,
            bv64_ptr_mul8 st.limbsPtr (Nat.lt_of_le_of_lt (Nat.le_succ idx) hidx1Lt)]
          have h :=
            loadVal_array64 (i := idx) hidxLt (fperm% hm : (array64 st.limbsPtr st.limbs ⋆ _) m)
          rwa [← list_getD_eq_getElem hidxLt (d := 0#64), hhdr] at h
        have hldL : loadVal m i64 (pool + 8#64) = some (BitVec.ofNat 64 st.len) :=
          loadVal_cell64 (fperm% hm)
        have hldC : loadVal m i64 (pool + 16#64) = some (BitVec.ofNat 64 st.limbs.length) :=
          loadVal_cell64 (fperm% hm)
        fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight; refine wp_ld hldHdr ?_
        refine wp_join0_same True ?_ ?_
        · intro _ _; dsimp only [Blocks.get_here]
          fsteps_straight; refine wp_ld hldL ?_; fsteps_straight; refine wp_ld hldC ?_
          fbranch hltNeed hgeNeed
          · exact hoom
          · exfalso
            have hneed :
                ((BitVec.ofNat 64 (2 * n + if za < 0 then 1 else 0) >>> (1 : Nat)) + 1).toNat =
                n + 1 := by
              rw [hdecLen, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
                bv64_ofNat_tn (Nat.lt_trans (Nat.add_lt_add_right hnm 1) (d_true rfl))]
            dsimp only [lift2, Arg.val] at hgeNeed
            rw [show (BitVec.toNat (1 : BitVec 64) % 64) = 1 by decide, hfr, hneed] at hgeNeed
            exact hfree hgeNeed
        · intro J hJ
          fbranch hnEq1 hnNe1
          · fbranch hnn1 hneg1
            · have hb1 : idx + 1 < st.limbs.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hn1 (idx + 1)) hlenL
              have hld1 : loadVal m i64 (st.limbsPtr + (((a >>> 1#64) - 1#64) + 1#64) * 8#64) =
                  some (st.limbs[idx + 1]'hb1) := by
                rw [show (a >>> 1#64) = (a >>> (1 : Nat)) from rfl, hidxBv,
                  show (BitVec.ofNat 64 idx + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (idx + 1)) by
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
                      ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]]
                exact loadVal_array64 hb1 (fperm% hm)
              fsteps_straight; refine wp_ld hld1 ?_
              fbranch hlimB hlimNe
              · have hn1' : n = 1 := by
                  dsimp only [lift2, Arg.val] at hnEq1
                  rw [show (BitVec.toNat (1 : BitVec 64) % 64) = 1 by decide, hdecLen] at hnEq1
                  have := congrArg BitVec.toNat hnEq1; rwa [bv64_biMax_tn hnm] at this
                have hzaNn : ¬ za < 0 := fun hlt => by
                  rw [show (1 : BitVec 64) = 1#64 from rfl] at hnn1
                  change (BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) &&& 1#64) ^^^
                    1#64 = 1#64 at hnn1
                  rw [hdecSgn] at hnn1; simp only [hlt, ↓reduceIte] at hnn1
                  exact absurd hnn1 (d_true rfl)
                have hsl1 : (st.limbs.drop (idx + 1)).take 1 = [st.limbs[idx + 1]'hb1] := by
                  rw [List.drop_eq_getElem_cons hb1, List.take_succ_cons, List.take_zero]
                change limbsVal ((st.limbs.drop (idx + 1)).take n) = za.natAbs at hval
                rw [hn1', hsl1, limbsVal_singleton, hlimB] at hval
                have hzaEq : za = 4611686018427387904 := by
                  rw [show (4611686018427387904 : BitVec 64).toNat = 4611686018427387904
                    from rfl] at hval
                  have hI : (za.natAbs : Int) = 4611686018427387904 := congrArg Int.ofNat hval.symm
                  rwa [Int.natAbs_of_nonneg (Int.not_lt.mp hzaNn)] at hI
                have hminInl : isInlineInt (-za) := by
                  rw [hzaEq]; exact ⟨Int.le_refl _, d_true rfl⟩
                change Q (0x8000000000000001#64, ()) m
                rw [← encodeInline_min, show (-4611686018427387904 : Int) = -za by rw [hzaEq]]
                exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st)
                  (Or.inr (Or.inl ⟨hminInl, rfl⟩)) hm0
              · fsteps_straight; exact hJ trivial
            · fsteps_straight; exact hJ trivial
          · fsteps_straight; exact hJ trivial

/-! ## 2. `bi_add_core_oom_wp`, `bi_add_oom_wp`, `bi_sub_oom_wp`, `bi_mul_oom_wp` -/

theorem bi_add_core_oom_wp (Γ : Env) (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec) (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec) (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, biAddCoreOomSpec xs m Q X → Func.wp Γ bi_add_core.body xs m Q X := by
  rintro ⟨pool, a, b, flipB, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hflip, hda, hdb, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  let zb' : Int := if flipB = 0#64 then zb else -zb
  let resZ : Int := if flipB = 0#64 then za + zb else za - zb
  have hresZEq : resZ = za + zb' := by
    rcases hflip with rfl | rfl <;> simp [resZ, zb', Int.sub_eq_add_neg]
  have hzb'Abs : zb'.natAbs = zb.natAbs := by rcases hflip with rfl | rfl <;> simp [zb']
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have hoom : Q (0#64, ()) m := hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  dsimp only [Func.wp, bi_add_core, bi_add_core_body]
  fbranch ha1 haNe1
  · have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp ha1
    refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
    intro J hJ
    fbranch hflNz hfl0
    · have hfl1 : flipB = 1#64 := by
        rcases hflip with rfl | rfl
        · exact absurd rfl hflNz
        · rfl
      refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
      dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
      have hz : (if flipB = 0#64 then za + zb else za - zb) = -zb := by simp [hfl1, ha0]
      rw [hz] at hQ; exact hJ _ _ (hQ res st' m' hwf' hExt hres hm')
    · fsteps_straight
      have hz : (if flipB = 0#64 then za + zb else za - zb) = zb := by simp [hfl0, ha0]
      rw [hz] at hQ; exact hJ _ _ (hQ b st m hwf (PoolState.Extends.refl st) (Or.inr hdb) hm)
  · fbranch hb1 hbNe1
    · have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb1; fsteps_straight
      have hz : (if flipB = 0#64 then za + zb else za - zb) = za := by
        rcases hflip with rfl | rfl <;> simp [hb0]
      rw [hz] at hQ; exact hQ a st m hwf (PoolState.Extends.refl st) (Or.inr hda) hm
    · have haNe0 : za ≠ 0 := fun h => haNe1 ((BigInt.Denotes.eq_one_iff hda).mpr h)
      have hbNe0 : zb ≠ 0 := fun h => hbNe1 ((BigInt.Denotes.eq_one_iff hdb).mpr h)
      refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
      refine ⟨st, za, R, hwf, hda, hm, ?_⟩
      refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
      have hnaToNat : (BitVec.ofNat 64 na).toNat = na := bv64_biMax_tn hnaMax
      have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax
      have hmaxLtMax : maxn < biMaxLimbs := Nat.max_lt.mpr ⟨hnaMax, hnbMax⟩
      fbranch hnaGtM hnaLeM
      · exact hoom
      fbranch hnbGtM hnbLeM
      · exact hoom
      fjoin_vars (inv := fun mx m1 => m = m1 ∧ mx = BitVec.ofNat 64 maxn)
      · rintro ⟨rfl, rfl⟩
        have hldScrC : loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
          unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
        have hneedLt64 : na + nb + maxn + 1 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right
          (Nat.add_lt_add (Nat.add_lt_add hnaMax hnbMax) hmaxLtMax) 1) (d_true rfl)
        have hneedBv :
            (BitVec.ofNat 64 na + BitVec.ofNat 64 nb + BitVec.ofNat 64 maxn + 1#64).toNat =
            na + nb + maxn + 1 := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, bv64_ofNat_tn hneedLt64]
        fsteps_straight; refine wp_ld hldScrC ?_
        fbranch htooBig hscrOk
        · exact hoom
        · have hscr : na + nb + maxn + 1 ≤ st.scratch.length := by
            rw [show (1 : BitVec 64) = 1#64 from rfl] at hscrOk
            change (BitVec.ofNat 64 na + BitVec.ofNat 64 nb + BitVec.ofNat 64 maxn + 1#64).toNat ≤
              _ at hscrOk
            rw [hneedBv, bv64_ofNat_tn (Nat.lt_trans hwf3 (d_true rfl))] at hscrOk; exact hscrOk
          have hscrA : na + nb + (maxn + 1) ≤ st.scratch.length := by
            rw [← Nat.add_assoc]; exact hscr
          have hldScrP : loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
            unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
          fsteps_straight; refine wp_ld hldScrP ?_
          let s1 := st.scratch.take na; let s2 := (st.scratch.drop na).take nb
          let s3 := (st.scratch.drop (na + nb)).take (maxn + 1)
          let s4 := st.scratch.drop (na + nb + (maxn + 1))
          have hs1 : s1.length = na :=
            List.length_take_of_le (Nat.le_trans (Nat.le_trans (Nat.le_add_right na nb)
              (Nat.le_add_right _ (maxn + 1))) hscrA)
          have hs2 : s2.length = nb :=
            list_dt_len (Nat.le_trans (Nat.le_add_right _ (maxn + 1)) hscrA)
          have hs3 : s3.length = maxn + 1 := list_dt_len hscrA
          have hs4 : na + nb + (maxn + 1) + s4.length = st.scratch.length := list_drop_add_len hscrA
          have hsp := array64_split4 st.scratchPtr st.scratch na nb (maxn + 1) hscrA
          have hpb := bv64_ptr_mul8 st.scratchPtr (k := na) (nat_biMax_lt58 hnaMax)
          have hpo := bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb)
            (nat_biMax_lt58 hnaMax) (nat_biMax_lt58 hnbMax)
          unfold BiPool.At at hm; rw [hsp] at hm
          refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
          refine ⟨st, za, s1, _, hwf, hda, Nat.le_of_eq hs1.symm,
            by unfold BiPool.LimbsAt at hm; fperm hm, ?_⟩
          intro aBuf m2 haBufLen haBufVal _ hm2; have haL : aBuf.length = na := haBufLen.trans hs1
          have hpb' : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * (8 : BitVec 64) =
              st.scratchPtr + BitVec.ofNat 64 (8 * na) := hpb
          refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨st, zb, s2, _, hwf, hdb, Nat.le_of_eq hs2.symm, by rw [hpb']; fperm hm2, ?_⟩
          intro bBuf m3 hbBufLen hbBufVal _ hm3; dsimp only; rw [hpb'] at hm3
          have hbL : bBuf.length = nb := hbBufLen.trans hs2
          have hm3' : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr aBuf ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + (maxn + 1)))) s4 ⋆
                R) m3 := by unfold BiPool.LimbsAt; fperm hm3
          have hanegEq := bi_oom_bv64_hdr_sign_bit (z := za) hnaMax
          have hbnegEq := bi_oom_bv64_hdr_sign_bit (z := zb) hnbMax
          have hbxor := bi_oom_sign_bit_xor hbNe0 hflip; dsimp only at hbxor
          have hzaBit := ite_bv01 (za < 0); have hzb'Bit := ite_bv01 (zb' < 0)
          have hpo' : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
              BitVec.ofNat 64 (biLimbs zb) * (8 : BitVec 64) =
              st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) := hpo
          have hmax1Lt64 : maxn + 1 < 2 ^ 64 :=
            Nat.lt_trans (Nat.add_lt_add_right hmaxLtMax 1) (d_true rfl)
          fsteps_straight; rw [hanegEq, hbnegEq, hbxor, hpb', hpo']
          fbranch hsame hdiff
          · refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨aBuf, bBuf, s3, _, by rw [hnaToNat, haL]; exact Nat.le_refl _,
              by rw [hnbToNat, hbL]; exact Nat.le_refl _,
              by rw [hnaToNat, hnbToNat, hs3]; exact Nat.le_refl _,
              by rw [hnaToNat, hnbToNat]; exact hmax1Lt64, fperm% hm3', ?_⟩
            dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4
            rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
            have hsumEq : (if (if za < 0 then 1#64 else 0#64) = 0#64 then
                ((za.natAbs + zb.natAbs : Nat) : Int)
                else -((za.natAbs + zb.natAbs : Nat) : Int)) = resZ := by
              rw [hresZEq, ← hzb'Abs]; exact bi_oom_add_same_sign za zb' hsame
            have habsEq : za.natAbs + zb.natAbs = resZ.natAbs := by
              rw [← hsumEq]; by_cases h : za < 0 <;>
                simp only [h, ↓reduceIte, show (1#64 = 0#64) = False from d_true rfl,
                  Int.natAbs_neg, Int.natAbs_natCast]
            rw [habsEq] at htnLe houtVal hsumEq ⊢
            exact bi_oom_pack_join4 (aBuf := aBuf) (bBuf := bBuf) hPackOom hwf hzaBit
              haL hbL (houtLen.trans hs3) hs4 (hs3 ▸ htnLe)
              (Nat.lt_of_le_of_lt (hs3 ▸ htnLe) hmax1Lt64) houtVal hsumEq (fperm% hm4) hQ
          · refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
            refine ⟨aBuf, bBuf, _, by rw [hnaToNat, haL]; exact Nat.le_refl _,
              by rw [hnbToNat, hbL]; exact Nat.le_refl _, fperm% hm3', ?_⟩
            rw [hnaToNat, hnbToNat, haBufVal, hbBufVal]; fbranch hceq hcne
            · have habEq : za.natAbs = zb.natAbs := by
                by_cases h1 : za.natAbs < zb.natAbs
                · simp [cmpResult64, h1] at hceq
                · by_cases h2 : zb.natAbs < za.natAbs
                  · simp [cmpResult64, h1, h2] at hceq
                  · exact Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
              have hres0 : resZ = 0 := by
                rw [hresZEq]; exact bi_oom_add_opp_zero za zb' hdiff (habEq.trans hzb'Abs.symm)
              let scr' := aBuf ++ bBuf ++ s3 ++ s4
              have hscr'Len : scr'.length = st.scratch.length := by
                simp only [scr', List.length_append, haL, hbL, hs3]; exact hs4
              let st'' : PoolState := { st with scratch := scr' }
              fsteps_straight
              refine hQ 1#64 st'' m3 ⟨hwf1, hwf2, by dsimp [st'']; rw [hscr'Len]; exact hwf3⟩
                ⟨rfl, rfl, rfl, by dsimp [st'']; exact hscr'Len, Nat.le_refl _, rfl⟩
                (Or.inr (by
                  change BigInt.Denotes st'' 1#64 resZ
                  rw [hres0]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) ?_
              unfold BiPool.At; unfold BiPool.LimbsAt at hm3' ⊢; dsimp only [st'']; rw [hscr'Len]
              have hjn := array64_join4 st.scratchPtr aBuf bBuf s3 s4 na nb (maxn + 1) haL hbL hs3
              rw [← hjn]; fperm hm3'
            · fbranch hcgt hcle
              · have hgt : zb.natAbs < za.natAbs := by
                  by_cases h1 : za.natAbs < zb.natAbs
                  · simp [cmpResult64, h1] at hcgt
                  · by_cases h2 : zb.natAbs < za.natAbs
                    · exact h2
                    · simp [cmpResult64, h1, h2] at hcgt
                refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                refine ⟨aBuf, bBuf, s3, _, by rw [hnaToNat, haL]; exact Nat.le_refl _,
                  by rw [hnbToNat, hbL]; exact Nat.le_refl _,
                  by rw [hnaToNat, hs3]; exact Nat.le_trans (Nat.le_max_left na nb) (Nat.le_succ _),
                  by rw [hnaToNat, hnbToNat, haBufVal, hbBufVal]; exact Nat.le_of_lt hgt,
                  fperm% hm3', ?_⟩
                dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4
                rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
                have hdiffEq : (if (if za < 0 then 1#64 else 0#64) = 0#64 then
                    ((za.natAbs - zb.natAbs : Nat) : Int)
                    else -((za.natAbs - zb.natAbs : Nat) : Int)) = resZ := by
                  rw [hresZEq, ← hzb'Abs]; exact bi_oom_add_opp_gt za zb' hdiff (hzb'Abs.symm ▸ hgt)
                have habsEq : za.natAbs - zb.natAbs = resZ.natAbs := by
                  rw [← hdiffEq]
                  by_cases h : za < 0 <;> simp [h, show (1#64 = 0#64) = False from d_true rfl]
                rw [habsEq] at htnLe houtVal hdiffEq ⊢
                exact bi_oom_pack_join4 (aBuf := aBuf) (bBuf := bBuf) hPackOom hwf hzaBit
                  haL hbL (houtLen.trans hs3) hs4 (hs3 ▸ htnLe)
                  (Nat.lt_of_le_of_lt (hs3 ▸ htnLe) hmax1Lt64) houtVal hdiffEq (fperm% hm4) hQ
              · have hlt : za.natAbs < zb.natAbs := by
                  by_cases h1 : za.natAbs < zb.natAbs
                  · exact h1
                  · by_cases h2 : zb.natAbs < za.natAbs
                    · simp [cmpResult64, h1, h2] at hcle
                    · exfalso; simp [cmpResult64, h1, h2] at hcne
                refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                refine ⟨bBuf, aBuf, s3, _, by rw [hnbToNat, hbL]; exact Nat.le_refl _,
                  by rw [hnaToNat, haL]; exact Nat.le_refl _,
                  by rw [hnbToNat, hs3]
                     exact Nat.le_trans (Nat.le_max_right na nb) (Nat.le_succ _),
                  by rw [hnaToNat, hnbToNat, haBufVal, hbBufVal]; exact Nat.le_of_lt hlt,
                  fperm% hm3', ?_⟩
                dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4
                rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
                have hdiffEq : (if (if zb' < 0 then 1#64 else 0#64) = 0#64 then
                    ((zb.natAbs - za.natAbs : Nat) : Int)
                    else -((zb.natAbs - za.natAbs : Nat) : Int)) = resZ := by
                  rw [hresZEq, ← hzb'Abs]; exact bi_oom_add_opp_lt za zb' hdiff (hzb'Abs.symm ▸ hlt)
                have habsEq : zb.natAbs - za.natAbs = resZ.natAbs := by
                  rw [← hdiffEq]
                  by_cases h : zb' < 0 <;> simp [h, show (1#64 = 0#64) = False from d_true rfl]
                rw [habsEq] at htnLe houtVal hdiffEq ⊢
                exact bi_oom_pack_join4 (aBuf := aBuf) (bBuf := bBuf) hPackOom hwf hzb'Bit
                  haL hbL (houtLen.trans hs3) hs4 (hs3 ▸ htnLe)
                  (Nat.lt_of_le_of_lt (hs3 ▸ htnLe) hmax1Lt64) houtVal hdiffEq (fperm% hm4) hQ
      · fbranch hgt hle
        · rw [hnaToNat, hnbToNat] at hgt
          exact hJ (BitVec.ofNat 64 na) m
            ⟨rfl, by congr 1; exact (Nat.max_eq_left (Nat.le_of_lt hgt)).symm⟩
        · rw [hnaToNat, hnbToNat] at hle
          exact hJ (BitVec.ofNat 64 nb) m ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

theorem bi_add_oom_wp (Γ : Env) (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hCoreOom : Γ.Has "bi_add_core" biAddCoreOomSpec) :
    ∀ xs m Q X, biAddOomSpec xs m Q X → Func.wp Γ bi_add.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, bi_add, bi_add_body]
  fbranch hodd hev
  · have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
    rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
    · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
      · refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st, R, hwf, hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
        dsimp only [lift2, Arg.val] at hres
        rw [show (1 : BitVec 64) = 1#64 from rfl,
          show (1#64).toNat % 64 = 1 from rfl,
          show (9223372036854775808 : BitVec 64) = biSignBit from rfl,
          show (encodeInline za >>> (1 : Nat)) = encodeInline za >>> 1#64 from rfl,
          show (encodeInline zb >>> (1 : Nat)) = encodeInline zb >>> 1#64 from rfl] at hres
        rw [encodeInline_sx hia, encodeInline_sx hib, bv64_ofInt_add_inline hia hib] at hres
        exact hQ res st' m' hwf' hExt hres hm'
      · exact absurd hib hni
    · exact absurd hia hni
  · refine wp_call_spec hCoreOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, zb, R, hwf, Or.inl rfl, hda, hdb, hm, ?_⟩
    dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
    exact hQ res st' m' hwf' hExt hres hm'

theorem bi_sub_oom_wp (Γ : Env) (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hCoreOom : Γ.Has "bi_add_core" biAddCoreOomSpec) :
    ∀ xs m Q X, biSubOomSpec xs m Q X → Func.wp Γ bi_sub.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, bi_sub, bi_sub_body]
  fbranch hodd hev
  · have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
    rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
    · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
      · refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st, R, hwf, hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
        dsimp only [lift2, Arg.val] at hres
        rw [show (1 : BitVec 64) = 1#64 from rfl,
          show (1#64).toNat % 64 = 1 from rfl,
          show (9223372036854775808 : BitVec 64) = biSignBit from rfl,
          show (encodeInline za >>> (1 : Nat)) = encodeInline za >>> 1#64 from rfl,
          show (encodeInline zb >>> (1 : Nat)) = encodeInline zb >>> 1#64 from rfl] at hres
        rw [encodeInline_sx hia, encodeInline_sx hib, bv64_ofInt_sub_inline hia hib] at hres
        exact hQ res st' m' hwf' hExt hres hm'
      · exact absurd hib hni
    · exact absurd hia hni
  · refine wp_call_spec hCoreOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, zb, R, hwf, Or.inr rfl, hda, hdb, hm, ?_⟩
    dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
    simp only [show ((1 : BitVec 64) = 0#64) = False from by decide, ↓reduceIte] at hres
    exact hQ res st' m' hwf' hExt hres hm'

theorem bi_mul_oom_wp (Γ : Env) (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec) (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, biMulOomSpec xs m Q X → Func.wp Γ bi_mul.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have hoom : Q (0#64, ()) m := hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  dsimp only [Func.wp, bi_mul, bi_mul_body]
  fbranch ha1 haNe1
  · have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp ha1
    fsteps_straight; exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [ha0, Int.zero_mul]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) hm
  fbranch hb1 hbNe1
  · have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb1
    fsteps_straight; exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [hb0, Int.mul_zero]; exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) hm
  have haNe0 : za ≠ 0 := fun h => haNe1 ((BigInt.Denotes.eq_one_iff hda).mpr h)
  have hbNe0 : zb ≠ 0 := fun h => hbNe1 ((BigInt.Denotes.eq_one_iff hdb).mpr h)
  have ⟨hrBit, hrSgn, hrVal⟩ := bi_oom_mul_sign_mag haNe0 hbNe0
  fbranch hodd hev
  · have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
    rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
    · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
      · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
        refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
        · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1Eq, hamagEq⟩; subst m1; dsimp only [Blocks.get_here]
          refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
          · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2Eq, hbmagEq⟩; subst m2; dsimp only [Blocks.get_here]
            have hum := umul128_nat amag bmag; dsimp only at hum; rw [hamagEq, hbmagEq] at hum
            have hrnegEq : (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64) =
                (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
              rw [haneg, hbneg]
            fbranch hhi0 hhiNe
            · have hloEq : (amag * bmag).toNat = za.natAbs * zb.natAbs := by
                have hloBv : (amag * bmag).toNat =
                    (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
                have hh0 : (BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64)).toNat = 0 := by
                  rw [Nat.shiftRight_eq_div_pow, ← hamagEq, ← hbmagEq, hhi0]; rfl
                rw [hh0, Nat.mul_zero, Nat.add_zero] at hum; rw [hloBv]; exact hum
              refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val, lift2]
              unfold BiPool.At at hm
              refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf,
                by rw [show (BitVec.toNat (63 : BitVec 64) % 64) = 63 by decide,
                  show (encodeInline za >>> (63 : Nat)) = encodeInline za >>> 63#64 from rfl,
                  show (encodeInline zb >>> (63 : Nat)) = encodeInline zb >>> 63#64 from rfl,
                  hrnegEq]; exact hrBit,
                fperm% hm, ?_⟩
              dsimp only; intro res st' m' hwf' hExt hscr hres hm'; fsteps_straight
              rw [show (BitVec.toNat (63 : BitVec 64) % 64) = 63 by decide,
                show (encodeInline za >>> (63 : Nat)) = encodeInline za >>> 63#64 from rfl,
                show (encodeInline zb >>> (63 : Nat)) = encodeInline zb >>> 63#64 from rfl,
                hrnegEq, hloEq, hrVal] at hres
              refine hQ res st' m' hwf' hExt hres ?_
              unfold BiPool.At; rw [hExt.2.1, hscr]; fperm hm'
            · have hfr := bi_oom_pool_free_bv hwf
              by_cases hfree3 : 3 ≤ st.freeLimbs
              · let lo := amag * bmag; let hi := BitVec.ofNat 64 (amag.toNat * bmag.toNat / 2 ^ 64)
                let rneg := (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64)
                unfold BiPool.At BiPool.LimbsAt at hm
                sym =>
                  fsteps
                  ftactic =>
                    rename_i m1 pk0 hpk0 _ _ m2 pk1 hpk1 _ _ m3 pk2 hpk2 _ _ m4 hm4
                    let limbs' := ((st.limbs.set st.len (4#64 ||| rneg)).set
                      (st.len + 1) lo).set (st.len + 2) hi
                    have hpk2Eq : pk2 = limbs' := by subst hpk2; subst hpk1; subst hpk0; rfl
                    subst hpk2Eq
                    have hlimbs'Len : limbs'.length = st.limbs.length := by simp [limbs']
                    let st' : PoolState := { st with len := st.len + 3, limbs := limbs' }
                    have hmulEq : lo.toNat + 2 ^ 64 * hi.toNat = (za * zb).natAbs := by
                      rw [Int.natAbs_mul]
                      have h1 : lo.toNat = (BitVec.ofNat 64 (za.natAbs * zb.natAbs)).toNat := by
                        simp [lo, BitVec.toNat_mul, BitVec.toNat_ofNat, hamagEq, hbmagEq]
                      have h2 : hi = BitVec.ofNat 64 ((za.natAbs * zb.natAbs) >>> 64) := by
                        simp [hi, hamagEq, hbmagEq, Nat.shiftRight_eq_div_pow]
                      rw [h1, h2]; exact hum
                    have hhiNe' : hi ≠ 0#64 := hhiNe
                    have ⟨hwf', hExt, _, hden'⟩ :=
                      bi_oom_mul_inline_2limb_denotes (rneg := rneg) hwf hfree3
                      (by dsimp only [rneg]; rw [hrnegEq]; exact hrBit)
                      (by dsimp only [rneg]; rw [hrnegEq]; exact hrSgn) hhiNe' hmulEq
                    have hlenBv : BitVec.ofNat 64 st.len + 3#64 = BitVec.ofNat 64 (st.len + 3) :=
                      (BitVec.ofNat_add st.len 3).symm
                    refine hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64) st' m4 hwf' hExt
                      (Or.inr hden') ?_
                    unfold BiPool.At BiPool.LimbsAt; dsimp only [st']
                    rw [hlimbs'Len, ← hlenBv]; fperm hm4
              · have hldL : loadVal m i64 (pool + 8#64) = some (BitVec.ofNat 64 st.len) := by
                  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
                have hldC : loadVal m i64 (pool + 16#64) =
                    some (BitVec.ofNat 64 st.limbs.length) := by
                  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
                fsteps_straight; refine wp_ld hldL ?_; fsteps_straight; refine wp_ld hldC ?_
                fbranch hlt3 hge3
                · exact hoom
                · rw [hfr, show (3 : BitVec 64).toNat = 3 from rfl] at hge3
                  exact False.elim (hfree3 hge3)
          · exact bi_oom_inline_mag_join hbneg hbmag
        · exact bi_oom_inline_mag_join haneg hamag
      · exact absurd hib hni
    · exact absurd hia hni
  · -- General multi-limb multiplication path
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, R, hwf, hda, hm, ?_⟩
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
    have hnaToNat : (BitVec.ofNat 64 na).toNat = na := bv64_biMax_tn hnaMax
    have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax
    fbranch hnaGt hnaLe
    · exact hoom
    fbranch hnbGt hnbLe
    · exact hoom
    have hldScrC : loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
      unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
    have h2abLt64 : 2 * (na + nb) < 2 ^ 64 := Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add hnaMax hnbMax) (d_true rfl)) (d_true rfl)
    have hneedBv : (2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb)).toNat = 2 * (na + nb) := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_mul, bv64_ofNat_tn h2abLt64]
    fsteps_straight; refine wp_ld hldScrC ?_
    fbranch hscrLt hscrOk
    · exact hoom
    have hscr : 2 * (na + nb) ≤ st.scratch.length := by
      rw [show (2 : BitVec 64) = 2#64 from rfl] at hscrOk
      change (2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb)).toNat ≤ _ at hscrOk
      rw [hneedBv, bv64_ofNat_tn (Nat.lt_trans hwf3 (d_true rfl))] at hscrOk; exact hscrOk
    have hscr2 : na + nb + (na + nb) ≤ st.scratch.length := by rw [← Nat.two_mul]; exact hscr
    have hldScrP : loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
      unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
    fsteps_straight; refine wp_ld hldScrP ?_
    let s1 := st.scratch.take na; let s2 := (st.scratch.drop na).take nb
    let s3 := (st.scratch.drop (na + nb)).take (na + nb)
    let s4 := st.scratch.drop (na + nb + (na + nb))
    have hs1 : s1.length = na := List.length_take_of_le
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right na nb) (Nat.le_add_right _ (na + nb))) hscr2)
    have hs2 : s2.length = nb := list_dt_len (Nat.le_trans (Nat.le_add_right _ (na + nb)) hscr2)
    have hs3 : s3.length = na + nb := list_dt_len hscr2
    have hs4 : na + nb + (na + nb) + s4.length = st.scratch.length := list_drop_add_len hscr2
    have hsp := array64_split4 st.scratchPtr st.scratch na nb (na + nb) hscr2
    have hpb := bv64_ptr_mul8 st.scratchPtr (k := na) (nat_biMax_lt58 hnaMax)
    have hpo := bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb)
      (nat_biMax_lt58 hnaMax) (nat_biMax_lt58 hnbMax)
    unfold BiPool.At at hm; rw [hsp] at hm
    refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, s1, _, hwf, hda, Nat.le_of_eq hs1.symm,
      by unfold BiPool.LimbsAt at hm; fperm hm, ?_⟩
    intro aBuf m2 haBufLen haBufVal _ hm2; have haL : aBuf.length = na := haBufLen.trans hs1
    have hpb' : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * na) := hpb
    refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨st, zb, s2, _, hwf, hdb, Nat.le_of_eq hs2.symm, by rw [hpb']; fperm hm2, ?_⟩
    intro bBuf m3 hbBufLen hbBufVal _ hm3; dsimp only; rw [hpb'] at hm3
    have hbL : bBuf.length = nb := hbBufLen.trans hs2
    have hanegEq := bi_oom_bv64_hdr_sign_bit (z := za) hnaMax
    have hbnegEq := bi_oom_bv64_hdr_sign_bit (z := zb) hnbMax
    have hpo' : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
        BitVec.ofNat 64 (biLimbs zb) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) := hpo
    have habLt64 : na + nb < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add hnaMax hnbMax) (d_true rfl)
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨aBuf, bBuf, s3, _, by rw [hnaToNat, haL]; exact Nat.le_refl _,
      by rw [hnbToNat, hbL]; exact Nat.le_refl _,
      by rw [hnaToNat, hnbToNat, hs3]; exact Nat.le_refl _,
      by rw [hnaToNat, hnbToNat]; exact habLt64,
      by rw [hpb', hpo']; fperm hm3, ?_⟩
    dsimp only; intro outBuf m4 houtLen htnLe houtVal hm4
    rw [hpb', hpo'] at hm4; rw [hnaToNat, hnbToNat, haBufVal, hbBufVal] at htnLe houtVal ⊢
    have habsMul : za.natAbs * zb.natAbs = (za * zb).natAbs := (Int.natAbs_mul za zb).symm
    rw [habsMul] at htnLe houtVal hrVal ⊢
    have hanegEq' : BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) &&& 1 =
        if za < 0 then 1#64 else 0#64 := hanegEq
    have hbnegEq' : BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) &&& 1 =
        if zb < 0 then 1#64 else 0#64 := hbnegEq
    dsimp only [lift2, Arg.val]; rw [hpb', hpo', hanegEq', hbnegEq']
    exact bi_oom_pack_join4 (aBuf := aBuf) (bBuf := bBuf) hPackOom hwf hrBit
      haL hbL (houtLen.trans hs3) hs4 (hs3 ▸ htnLe) (Nat.lt_of_le_of_lt (hs3 ▸ htnLe) habLt64)
      houtVal hrVal (fperm% [BiPool.LimbsAt] hm4) hQ

/-! ## 3. `bi_divmod_oom_wp`, `bi_gcd_oom_wp`, `br_normalize_oom_wp` -/

private abbrev scr7 (p : BitVec 64) (na nb : Nat)
    (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p s1 ⋆
  array64 (p + BitVec.ofNat 64 (8 * na)) s2 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7

private abbrev divmodPackExpr (pool qNeg qPtr qLen remOut rPtr rLen : Val i64) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
    (Arg.var pool, Arg.var qNeg, Arg.var qPtr, Arg.var qLen, ()) fun pq =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pq.fst, Arg.imm 0, ())) fun p0 =>
  Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var pq.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var remOut, Arg.imm 0, ()))
      fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (Arg.var pool, Arg.imm 0, Arg.var rPtr, Arg.var rLen, ()) fun pr =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr.fst, Arg.imm 0, ()))
        fun p2 =>
      Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.store (Arg.var pr.fst) (Arg.var remOut) (Expr.jump Js.fst (Arg.var pr.fst, ()))))
      (Expr.jump Js.fst (Arg.imm 1, ())))

private theorem bi_oom_divmod_pack_ret {Γ : Env}
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec)
    {pool remOut oldRem qNeg : BitVec 64} {st : PoolState} {za zb : Int}
    {s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)} {na nb qIdx rIdx qLen rLen : Nat}
    {qBuf rBuf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0) (hqNeg : qNeg = 0#64 ∨ qNeg = 1#64)
    (hs1 : s1.length = na) (hs2 : s2.length = nb) (hs3 : s3.length = na) (hs4 : s4.length = nb)
    (hs5 : s5.length = na + 1) (hs6 : s6.length = nb)
    (hs7 : 3 * na + 3 * nb + 1 + s7.length = st.scratch.length)
    (hqBufLe : qLen ≤ qBuf.length) (hrBufLe : rLen ≤ rBuf.length)
    (hqLenLt : qLen < 2 ^ 64) (hrLenLt : rLen < 2 ^ 64)
    (hqVal : (if qNeg = 0#64 then (limbsVal (qBuf.take qLen) : Int)
      else -(limbsVal (qBuf.take qLen) : Int)) = za.ediv zb)
    (hrVal : (limbsVal (rBuf.take rLen) : Int) = za.emod zb)
    (hqSel : qIdx = na + nb ∧ qBuf = s3 ∨ qIdx = 2 * na + 2 * nb ∧ qBuf = s5)
    (hrSel : rIdx = 2 * na + nb ∧ rBuf = s4 ∨ rIdx = 3 * na + 2 * nb + 1 ∧ rBuf = s6)
    (hm : (BiPool.LimbsAt pool st ⋆ scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 ⋆
      optCell64 remOut oldRem ⋆ R) m)
    (hQ : ∀ qh rh st' m', st'.Wf → st.Extends st' →
      (qh = 0#64 ∨ (zb ≠ 0 ∧ BigInt.Denotes st' qh (za.ediv zb) ∧
        (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)))) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (divmodPackExpr pool qNeg (st.scratchPtr + BitVec.ofNat 64 (8 * qIdx))
      (BitVec.ofNat 64 qLen) remOut (st.scratchPtr + BitVec.ofNat 64 (8 * rIdx))
      (BitVec.ofNat 64 rLen)) m := by
  dsimp only [divmodPackExpr]
  have hqToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLenLt]
  have hrToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLenLt]
  let scr' := s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7
  have hscr'Len : scr'.length = st.scratch.length := by
    simp only [scr', List.length_append, hs1, hs2, hs3, hs4, hs5, hs6,
      nat_dm1, nat_dm2, nat_dm3, nat_dm4]; exact hs7
  have hjn7 : scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 = array64 st.scratchPtr scr' := by
    have h := array64_join7_oom st.scratchPtr s1 s2 s3 s4 s5 s6 s7
      na nb na nb (na + 1) nb hs1 hs2 hs3 hs4 hs5 hs6
    rw [nat_dm1, nat_dm2, nat_dm3, nat_dm4] at h; exact h
  have mkAt : ∀ (st' : PoolState) (rh : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' → st'.scratch = st.scratch →
      (BiPool.LimbsAt pool st' ⋆ scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 ⋆
        optCell64 remOut rh ⋆ R) m' →
      ∃ st'' : PoolState, st''.Wf ∧ st.Extends st'' ∧ st'.Extends st'' ∧
        (BiPool.At pool st'' ⋆ optCell64 remOut rh ⋆ R) m' := by
    intro st' rh m' hwf' hExt hscr hmem; let st'' : PoolState := { st' with scratch := scr' }
    refine ⟨st'', ⟨hwf'.1, hwf'.2.1, by dsimp [st'']; rw [hscr'Len]; exact hwf.2.2⟩,
      ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp [st'']; exact hscr'Len,
        hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩,
      ⟨rfl, rfl, rfl, by simp only [st'', hscr'Len, hscr], Nat.le_refl _, rfl⟩, ?_⟩
    unfold BiPool.At; unfold BiPool.LimbsAt at hmem ⊢; dsimp only [st'']; rw [hExt.2.1, hscr'Len]
    have hsc : st'.scratch.length = st.scratch.length := hExt.2.2.2.1
    rw [hExt.2.1, hsc] at hmem; rw [← hjn7]; unfold scr7 at hmem ⊢; fperm hmem
  refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
  have hstep1 : ∃ Rq : Mem 64 → Prop,
      (BiPool.LimbsAt pool st ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * qIdx)) qBuf ⋆ Rq) m ∧
      (∀ (st1 : PoolState) (m1 : Mem 64),
        (BiPool.LimbsAt pool st1 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * qIdx)) qBuf ⋆ Rq) m1 →
        (BiPool.LimbsAt pool st1 ⋆ scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 ⋆
          optCell64 remOut oldRem ⋆ R) m1) := by
    unfold scr7 at hm ⊢
    rcases hqSel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, fperm% hm, fun _ _ h => fperm% h⟩
    · refine ⟨_, fperm% hm, fun _ _ h => fperm% h⟩
  obtain ⟨Rq, hRqPre, hRqPost⟩ := hstep1
  refine ⟨st, qBuf, Rq, hwf, hqNeg, by rw [hqToNat]; exact hqBufLe, hRqPre, ?_⟩
  dsimp only; intro qh st1 m1 hwf1 hExt1 hscr1 hqRes hm1
  have hm1Full := hRqPost st1 m1 hm1; rw [hqToNat, hqVal] at hqRes
  fbranch hq0 hqNe
  · obtain ⟨st1', hwf1', hExt1', _, hm1At⟩ := mkAt st1 oldRem m1 hwf1 hExt1 hscr1 hm1Full
    fsteps_straight; exact hQ 0#64 oldRem st1' m1 hwf1' hExt1' (Or.inl rfl) hm1At
  · have hqDen : BigInt.Denotes st1 qh (za.ediv zb) := by
      rcases hqRes with h | h
      · exact absurd h hqNe
      · exact h
    refine wp_join_group (ts := [i64]) (fun _ m' => Q (qh, ()) m') (fun _ _ _ h => h) ?_
    intro J hJ
    fbranch hremNe hrem0
    · have hstep2 : ∃ Rr : Mem 64 → Prop,
          (BiPool.LimbsAt pool st1 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * rIdx)) rBuf ⋆ Rr) m1 ∧
          (∀ (st2 : PoolState) (m2 : Mem 64),
            (BiPool.LimbsAt pool st2 ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * rIdx)) rBuf ⋆ Rr) m2 →
            (BiPool.LimbsAt pool st2 ⋆ scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 ⋆
              optCell64 remOut oldRem ⋆ R) m2) := by
        unfold scr7 at hm1Full ⊢
        rcases hrSel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨_, fperm% hm1Full, fun _ _ h => fperm% h⟩
        · refine ⟨_, fperm% hm1Full, fun _ _ h => fperm% h⟩
      obtain ⟨Rr, hRrPre, hRrPost⟩ := hstep2
      refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, rBuf, Rr, hwf1, Or.inl rfl, by rw [hrToNat]; exact hrBufLe, hRrPre, ?_⟩
      dsimp only; intro rh st2 m2 hwf2 hExt12 hscr2 hrRes hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hm2Full := hRrPost st2 m2 hm2; simp only [hrToNat, hrVal] at hrRes
      fbranch hr0 hrNe
      · obtain ⟨st2', hwf2', hExt2', _, hm2At⟩ :=
          mkAt st2 oldRem m2 hwf2 hExt02 (hscr2.trans hscr1) hm2Full
        fsteps_straight; exact hQ 0#64 oldRem st2' m2 hwf2' hExt2' (Or.inl rfl) hm2At
      · have hrDen : BigInt.Denotes st2 rh (za.emod zb) := by
          rcases hrRes with h | h
          · exact absurd h hrNe
          · exact h
        have hremNe' : remOut ≠ 0#64 := hremNe
        unfold optCell64 at hm2Full; simp only [hremNe', ↓reduceIte] at hm2Full
        obtain ⟨hok, hm3⟩ := store_cell64 rh (fperm% hm2Full : (cell64 remOut oldRem ⋆ _) m2)
        have hm3Full : (BiPool.LimbsAt pool st2 ⋆ scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 ⋆
            optCell64 remOut rh ⋆ R) (storeMem m2 i64 remOut rh) := by
          unfold optCell64 scr7; simp only [hremNe', ↓reduceIte]; fperm hm3
        obtain ⟨st2', hwf2', hExt2', hExt22', hm3At⟩ :=
          mkAt st2 rh _ hwf2 hExt02 (hscr2.trans hscr1) hm3Full
        refine wp_st hok ?_; fsteps_straight; refine hJ (rh, ()) _ ?_
        exact hQ qh rh st2' _ hwf2' hExt2'
          (Or.inr ⟨hbNe0, BigInt.Denotes.mono (PoolState.Extends.trans hExt12 hExt22') hqDen,
            fun _ => ⟨hrNe, BigInt.Denotes.mono hExt22' hrDen⟩⟩) hm3At
    · obtain ⟨st1', hwf1', hExt1', hExt11', hm1At⟩ := mkAt st1 oldRem m1 hwf1 hExt1 hscr1 hm1Full
      fsteps_straight; exact hJ (1#64, ()) m1
        (hQ qh oldRem st1' m1 hwf1' hExt1'
          (Or.inr ⟨hbNe0, BigInt.Denotes.mono hExt11' hqDen, fun h => absurd hrem0 h⟩) hm1At)

private theorem bi_divmod_oom_adjust_wp {Γ : Env}
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec)
    {pool remOut oldRem : BitVec 64} {st : PoolState} {za zb : Int}
    {aBuf bBuf qBuf rBuf s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hqLen : qBuf.length = biLimbs za) (hrLen : rBuf.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hqBufVal : limbsVal (qBuf.take (biLimbs za)) = za.natAbs / zb.natAbs)
    (hrBufVal : limbsVal (rBuf.take (biLimbs zb)) = za.natAbs % zb.natAbs)
    (hm4Clean : (BiPool.LimbsAt pool st ⋆
      scr7 st.scratchPtr (biLimbs za) (biLimbs zb) aBuf bBuf qBuf rBuf s5 s6 s7 ⋆
      optCell64 remOut oldRem ⋆ R) m4)
    (hQ : ∀ qh rh st' m', st'.Wf → st.Extends st' →
      (qh = 0#64 ∨ (zb ≠ 0 ∧ BigInt.Denotes st' qh (za.ediv zb) ∧
        (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)))) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    let qLen := trimLenLoop qBuf na; let rLen := trimLenLoop rBuf nb
    let qn := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))
    let pTq := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))
    let pTr := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          divmodPackExpr pool qn pQ (BitVec.ofNat 64 qLen) remOut pR (BitVec.ofNat 64 rLen))
          Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
          (Arg.var (if za < 0 then 1#64 else 0#64), Arg.imm 0, ())) fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
            (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())) fun p2 =>
          Expr.jnz (Arg.var p2.fst)
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
              (Arg.var pQ, Arg.var (BitVec.ofNat 64 qLen), Arg.var pTq, ()) fun ptq =>
            Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
              (Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
                Arg.var pR, Arg.var (BitVec.ofNat 64 rLen), Arg.var pTr, ()) fun ptr =>
            divmodPackExpr pool qn pTq ptq.fst remOut pTr ptr.fst)
            (Expr.jump Js.fst ()))
          (Expr.jump Js.fst ())) m4 := by
  dsimp only; let na := biLimbs za; let nb := biLimbs zb
  let qLen := trimLenLoop qBuf na; let rLen := trimLenLoop rBuf nb
  have hqLenLe : qLen ≤ na := trimLenLoop_le qBuf na
  have hrLenLe : rLen ≤ nb := trimLenLoop_le rBuf nb
  have hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs :=
    (limbsVal_trimLenLoop qBuf na (Nat.le_of_eq hqLen.symm)).trans hqBufVal
  have hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs :=
    (limbsVal_trimLenLoop rBuf nb (Nat.le_of_eq hrLen.symm)).trans hrBufVal
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax
  have ⟨hqBit, hqSignEq⟩ := bi_oom_qneg_bit za zb
  have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  refine wp_join0_same (¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0)) ?_ ?_
  · intro _ hnot; dsimp only [Blocks.get_here]
    exact bi_oom_divmod_pack_ret (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
      (s5 := s5) (s6 := s6) (qBuf := qBuf) (rBuf := rBuf)
      hPackOom hwf hbNe0 hqBit haLen hbLen hqLen hrLen hs5 hs6 hs7
      (hqLen.symm ▸ hqLenLe) (hrLen.symm ▸ hrLenLe)
      (Nat.lt_of_le_of_lt hqLenLe (Nat.lt_trans hnaMax (d_true rfl)))
      (Nat.lt_of_le_of_lt hrLenLe (Nat.lt_trans hnbMax (d_true rfl)))
      (by rw [hqSignEq, hqLenVal, hediv]; simp [hnot])
      (by rw [hrLenVal, hemod]; simp [hnot])
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hm4Clean hQ
  · intro J hJ
    fbranch haNegB haPosB
    · have haNeg : za < 0 :=
        Decidable.byContradiction fun h => haNegB (by simp only [h, ↓reduceIte]; rfl)
      fbranch hrNe0 hrEq0
      · have hr0Ne : za.natAbs % zb.natAbs ≠ 0 := fun h0 =>
          hrNe0 (by
            have : trimLenLoop rBuf nb = 0 :=
              (trimLenLoop_eq_zero_iff rBuf nb (Nat.le_of_eq hrLen.symm)).mpr (by rw [hrBufVal, h0])
            rw [this]; rfl)
        have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨haNeg, hr0Ne⟩
        have hqLenToNat : (BitVec.ofNat 64 qLen).toNat = qLen :=
          bv64_biMax_tn (Nat.lt_of_le_of_lt hqLenLe hnaMax)
        have hrLenToNat : (BitVec.ofNat 64 rLen).toNat = rLen :=
          bv64_biMax_tn (Nat.lt_of_le_of_lt hrLenLe hnbMax)
        refine wp_call_spec hAdd1 ?_; dsimp only [vals, Arg.val]
        refine ⟨qBuf, s5, _, by rw [hqLenToNat, hqLen]; exact hqLenLe,
          by rw [hqLenToNat, hs5]; exact Nat.add_le_add_right hqLenLe 1,
          by rw [hqLenToNat]
             exact Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hqLenLe hnaMax) 1)
               (d_true rfl),
          by unfold scr7 at hm4Clean; fperm hm4Clean, ?_⟩
        intro tqBuf m5 htqLen htqTnLe htqVal hm5; rw [hqLenToNat, hqLenVal] at htqTnLe htqVal ⊢
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨bBuf, rBuf, s6, _, by rw [hnbToNat, hbLen]; exact Nat.le_refl _,
          by rw [hrLenToNat, hrLen]; exact hrLenLe, by rw [hnbToNat, hs6]; exact Nat.le_refl _, by
            rw [hnbToNat, hrLenToNat, hbVal, hrLenVal]
            exact Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)),
          fperm% hm5, ?_⟩
        intro trBuf m6 htrLen htrTnLe htrVal hm6
        rw [hnbToNat, hrLenToNat, hbVal, hrLenVal] at htrTnLe htrVal ⊢
        have hqBit' : (1#64 ^^^ if zb < 0 then 1#64 else 0#64) = 0#64 ∨
            (1#64 ^^^ if zb < 0 then 1#64 else 0#64) = 1#64 := by
          by_cases h : zb < 0 <;> simp [h]
        have hqSignEq' : ∀ m : Nat, (if (1#64 ^^^ if zb < 0 then 1#64 else 0#64) = 0#64 then
            (m : Int) else -(m : Int)) = if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int) :=
          fun m => by simpa [haNeg] using hqSignEq m
        simp only [haNeg, ↓reduceIte]
        exact bi_oom_divmod_pack_ret (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
          (s5 := tqBuf) (s6 := trBuf) (qBuf := tqBuf) (rBuf := trBuf)
          hPackOom hwf hbNe0 hqBit' haLen hbLen hqLen hrLen
          (htqLen.trans hs5) (htrLen.trans hs6) hs7
          (htqLen.symm ▸ htqTnLe) (htrLen.symm ▸ htrTnLe)
          (Nat.lt_of_le_of_lt (hs5 ▸ htqTnLe)
            (Nat.lt_trans (Nat.add_lt_add_right hnaMax 1) (d_true rfl)))
          (Nat.lt_of_le_of_lt (hs6 ▸ htrTnLe) (Nat.lt_trans hnbMax (d_true rfl)))
          (by rw [hqSignEq', htqVal, hediv]; simp [hcond])
          (by rw [htrVal, hemod]; simp [hcond])
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by unfold scr7; fperm hm6) hQ
      · have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := fun ⟨_, h2⟩ => by
          have hr0 : rLen = 0 := by
            have := congrArg BitVec.toNat hrEq0
            rwa [bv64_biMax_tn (Nat.lt_of_le_of_lt hrLenLe hnbMax)] at this
          exact h2 (by rw [← hrLenVal, hr0]; rfl)
        fsteps_straight; exact hJ hnot
    · have haPos : ¬ za < 0 := fun h => by simp [h] at haPosB
      fsteps_straight; exact hJ fun ⟨h, _⟩ => haPos h

theorem bi_divmod_oom_wp (Γ : Env) (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec) (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, biDivModOomSpec xs m Q X → Func.wp Γ bi_divmod.body xs m Q X := by
  rintro ⟨pool, a, b, remOut, ⟨⟩⟩ m Q X ⟨st, za, zb, oldRem, R, hwf, hda, hdb, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have hoom : Q (0#64, ()) m := hQ 0#64 oldRem st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  dsimp only [Func.wp, bi_divmod, bi_divmod_body]
  fbranch hb1 hbNe1
  · exact hoom
  have hbNe0 : zb ≠ 0 := fun h => hbNe1 ((BigInt.Denotes.eq_one_iff hdb).mpr h)
  fbranch ha1 haNe1
  · have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp ha1
    refine wp_join0 (fun m1 => ∃ rh, (remOut ≠ 0#64 → rh = 1#64) ∧
      (BiPool.At pool st ⋆ optCell64 remOut rh ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨rh, hrh, hm1⟩; dsimp only [Blocks.get_here]; fsteps_straight
      exact hQ 1#64 rh st m1 hwf (PoolState.Extends.refl st)
        (Or.inr ⟨hbNe0, by
            rw [ha0, show Int.ediv 0 zb = 0 from Int.zero_ediv zb]
            exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩,
          fun hne => ⟨by rw [hrh hne]; decide, by
            rw [hrh hne, ha0, show Int.emod 0 zb = 0 from Int.zero_emod zb]
            exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩⟩⟩)
        hm1
    · intro J hJ
      fbranch hremNe hrem0
      · have hremNe' : remOut ≠ 0#64 := hremNe
        unfold optCell64 at hm; simp only [hremNe', ↓reduceIte] at hm
        obtain ⟨hok, hm1⟩ := store_cell64 1#64
          (fperm% hm : (cell64 remOut oldRem ⋆ _) m)
        refine wp_st_imm hok ?_; fsteps_straight; refine hJ _ ⟨1#64, fun _ => rfl, ?_⟩
        unfold optCell64; simp only [hremNe', ↓reduceIte]; fperm hm1
      · fsteps_straight; exact hJ m ⟨oldRem, fun h => absurd hrem0 h, hm⟩
  have haNe0 : za ≠ 0 := fun h => haNe1 ((BigInt.Denotes.eq_one_iff hda).mpr h)
  have ⟨hqBit, hqSignEq⟩ := bi_oom_qneg_bit za zb
  have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  fbranch hodd hev
  · -- Inline fast path
    have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
    rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
    · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
      · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
        refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
        · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1Eq, hamagEq⟩; subst m1; dsimp only [Blocks.get_here]
          refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
          · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2Eq, hbmagEq⟩; subst m2; dsimp only [Blocks.get_here]
            have hbmagNe0 : bmag ≠ 0#64 := fun h0 =>
              hbNe0 (Int.natAbs_eq_zero.mp (by rw [← hbmagEq, h0]; rfl))
            have hq0Nat : (amag / bmag).toNat = za.natAbs / zb.natAbs := by
              rw [BitVec.toNat_udiv, hamagEq, hbmagEq]
            have hr0Nat : (amag % bmag).toNat = za.natAbs % zb.natAbs := by
              rw [BitVec.toNat_umod, hamagEq, hbmagEq]
            have hqnEq : (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64) =
                (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
              rw [haneg, hbneg]
            refine wp_udiv_of hbmagNe0 ?_; refine wp_urem_of hbmagNe0 ?_
            fsteps_straight; dsimp only [lift2, Arg.val]
            rw [show (BitVec.toNat (63 : BitVec 64) % 64) = 63 by decide]
            refine wp_join_group (ts := [i64, i64])
              (fun mv m' => m' = m ∧
                mv.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
                  za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs) ∧
                mv.2.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
                  zb.natAbs - za.natAbs % zb.natAbs else za.natAbs % zb.natAbs)) ?_ ?_
            · rintro _ ⟨qMag, rVal, ⟨⟩⟩ m3 ⟨hm3Eq, hqMagEq, hrValEq⟩; subst m3
              dsimp only [Blocks.get_here]
              refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val, lift2]
              unfold BiPool.At at hm
              refine ⟨st, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R, hwf,
                by rw [show encodeInline za >>> (63 : Nat) = encodeInline za >>> 63#64 from rfl,
                  show encodeInline zb >>> (63 : Nat) = encodeInline zb >>> 63#64 from rfl, hqnEq]
                   exact hqBit,
                fperm% hm, ?_⟩
              dsimp only; intro qh st1 m4 hwf1' hExt1 hscr1 hqRes hm4
              have hqZ : (if (encodeInline za >>> 63#64) ^^^ (encodeInline zb >>> 63#64) = 0#64
                  then (qMag.toNat : Int) else -(qMag.toNat : Int)) = za.ediv zb := by
                rw [hqnEq, hqSignEq, hqMagEq]; exact hediv.symm
              rw [show encodeInline za >>> (63 : Nat) = encodeInline za >>> 63#64 from rfl,
                show encodeInline zb >>> (63 : Nat) = encodeInline zb >>> 63#64 from rfl,
                hqZ] at hqRes
              fbranch hq0 hqNe
              · fsteps_straight; refine hQ 0#64 oldRem st1 m4 hwf1' hExt1 (Or.inl rfl) ?_
                unfold BiPool.At; rw [hExt1.2.1, hscr1]; fperm hm4
              · have hqDen : BigInt.Denotes st1 qh (za.ediv zb) := by
                  rcases hqRes with h | h
                  · exact absurd h hqNe
                  · exact h
                refine wp_join0 (fun m' => Q (qh, ()) m') (fun _ _ h => h) ?_
                intro J hJ
                fbranch hremNe hrem0
                · refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val]
                  refine ⟨st1, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
                    hwf1', Or.inl rfl, fperm% hm4, ?_⟩
                  dsimp only; intro rh st2 m5 hwf2' hExt12 hscr2 hrRes hm5
                  simp only [hrValEq, ← hemod] at hrRes
                  have hExt02 := PoolState.Extends.trans hExt1 hExt12
                  fbranch hr0 hrNe
                  · fsteps_straight; refine hQ 0#64 oldRem st2 m5 hwf2' hExt02 (Or.inl rfl) ?_
                    unfold BiPool.At; rw [hExt02.2.1, hscr2, hscr1]; fperm hm5
                  · have hrDen : BigInt.Denotes st2 rh (za.emod zb) := by
                      rcases hrRes with h | h
                      · exact absurd h hrNe
                      · exact h
                    have hremNe' : remOut ≠ 0#64 := hremNe
                    unfold optCell64 at hm5; simp only [hremNe', ↓reduceIte] at hm5
                    obtain ⟨hok, hm6⟩ := store_cell64 rh (fperm% hm5 :
                      (cell64 remOut oldRem ⋆ _) m5)
                    refine wp_st hok ?_; fsteps_straight; refine hJ _ ?_
                    refine hQ qh rh st2 _ hwf2' hExt02
                      (Or.inr ⟨hbNe0, BigInt.Denotes.mono hExt12 hqDen, fun _ => ⟨hrNe, hrDen⟩⟩) ?_
                    unfold BiPool.At optCell64; simp only [hremNe', ↓reduceIte]
                    rw [hExt02.2.1, hscr2, hscr1]; fperm hm6
                · fsteps_straight; refine hJ m4 (hQ qh oldRem st1 m4 hwf1' hExt1
                    (Or.inr ⟨hbNe0, hqDen, fun h => absurd hrem0 h⟩) ?_)
                  unfold BiPool.At; rw [hExt1.2.1, hscr1]; fperm hm4
            · intro J hJ
              fbranch haNegB haPosB
              · have hanegT : za < 0 := by
                  by_cases h : za < 0
                  · exact h
                  · rw [show encodeInline za >>> (63 : Nat) = encodeInline za >>> 63#64 from rfl,
                      haneg] at haNegB; simp [h] at haNegB
                fbranch hrNe0 hrEq0
                · have hr0Ne : za.natAbs % zb.natAbs ≠ 0 := fun h0 =>
                    hrNe0 (BitVec.eq_of_toNat_eq (by rw [hr0Nat, h0]; rfl))
                  have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨hanegT, hr0Ne⟩
                  have hq1 : (amag / bmag + 1#64).toNat = za.natAbs / zb.natAbs + 1 := by
                    rw [BitVec.toNat_add, hq0Nat, show (1#64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                        (Nat.add_le_add_right
                          (Nat.le_trans (Nat.div_le_self _ _) (isInlineInt_natAbs_le hia)) 1)
                        (d_true rfl))]
                  have hr1 : (bmag - amag % bmag).toNat = zb.natAbs - za.natAbs % zb.natAbs := by
                    have hlt : (amag % bmag).toNat < bmag.toNat := by
                      rw [hr0Nat, hbmagEq]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt)),
                      hbmagEq, hr0Nat]
                  fsteps_straight; exact hJ _ m ⟨rfl, by simp [hcond, hq1], by simp [hcond, hr1]⟩
                · have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := fun ⟨_, h2⟩ =>
                    h2 (by have := congrArg BitVec.toNat hrEq0; rwa [hr0Nat] at this)
                  fsteps_straight
                  exact hJ _ m ⟨rfl, by simp [hnot, hq0Nat], by simp [hnot, hr0Nat]⟩
              · have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := fun ⟨h1, _⟩ => by
                  rw [show encodeInline za >>> (63 : Nat) = encodeInline za >>> 63#64 from rfl,
                    haneg] at haPosB; simp [h1] at haPosB
                fsteps_straight; exact hJ _ m ⟨rfl, by simp [hnot, hq0Nat], by simp [hnot, hr0Nat]⟩
          · exact bi_oom_inline_mag_join hbneg hbmag
        · exact bi_oom_inline_mag_join haneg hamag
      · exact absurd hib hni
    · exact absurd hia hni
  · -- General multi-limb division path
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, optCell64 remOut oldRem ⋆ R, hwf, hda, fperm% hm, ?_⟩
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, zb, optCell64 remOut oldRem ⋆ R, hwf, hdb, fperm% hm, ?_⟩
    have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
    have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
    have hnaToNat : (BitVec.ofNat 64 na).toNat = na := bv64_biMax_tn hnaMax
    have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax
    fbranch hnaGt hnaLe
    · exact hoom
    fbranch hnbGt hnbLe
    · exact hoom
    have hldScrC : loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
      unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
    have hneedBv := bi_oom_divmod_need_bv hnaMax hnbMax; fsteps_straight; refine wp_ld hldScrC ?_
    fbranch hscrLt hscrOk
    · exact hoom
    have hscr : 3 * na + 3 * nb + 1 ≤ st.scratch.length := by
      rw [show (3 : BitVec 64) = 3#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl] at hscrOk
      change (3#64 * BitVec.ofNat 64 na + 3#64 * BitVec.ofNat 64 nb + 1#64).toNat ≤ _ at hscrOk
      rw [hneedBv, bv64_ofNat_tn (Nat.lt_trans hwf3 (d_true rfl))] at hscrOk; exact hscrOk
    have hldScrP : loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
      unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
    fsteps_straight; refine wp_ld hldScrP ?_
    let s1 := st.scratch.take na; let s2 := (st.scratch.drop na).take nb
    let s3 := (st.scratch.drop (na + nb)).take na; let s4 := (st.scratch.drop (2 * na + nb)).take nb
    let s5 := (st.scratch.drop (2 * na + 2 * nb)).take (na + 1)
    let s6 := (st.scratch.drop (3 * na + 2 * nb + 1)).take nb
    let s7 := st.scratch.drop (3 * na + 3 * nb + 1)
    have h6 : 3 * na + 2 * nb + 1 + nb ≤ st.scratch.length := by rw [nat_dm4]; exact hscr
    have h5 : 2 * na + 2 * nb + (na + 1) ≤ st.scratch.length := by
      rw [nat_dm3]; exact Nat.le_trans (Nat.le_add_right _ nb) h6
    have h4 : 2 * na + nb + nb ≤ st.scratch.length := by
      rw [nat_dm2]; exact Nat.le_trans (Nat.le_add_right _ (na + 1)) h5
    have h3 : na + nb + na ≤ st.scratch.length := by
      rw [nat_dm1]; exact Nat.le_trans (Nat.le_add_right _ nb) h4
    have h2 : na + nb ≤ st.scratch.length := Nat.le_trans (Nat.le_add_right _ na) h3
    have hs1 : s1.length = na := List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ nb) h2)
    have hs2 : s2.length = nb := list_dt_len h2; have hs3 : s3.length = na := list_dt_len h3
    have hs4 : s4.length = nb := list_dt_len h4; have hs5 : s5.length = na + 1 := list_dt_len h5
    have hs6 : s6.length = nb := list_dt_len h6
    have hs7 : 3 * na + 3 * nb + 1 + s7.length = st.scratch.length := list_drop_add_len hscr
    have hsp7 : array64 st.scratchPtr st.scratch =
        scr7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 := by
      have h := array64_split7_oom st.scratchPtr st.scratch na nb na nb (na + 1) nb
        (by rw [nat_dm1, nat_dm2, nat_dm3, nat_dm4]; exact hscr)
      rw [nat_dm1, nat_dm2, nat_dm3, nat_dm4] at h; exact h
    have hna58 : na < 2 ^ 58 := nat_biMax_lt58 hnaMax
    have hnb58 : nb < 2 ^ 58 := nat_biMax_lt58 hnbMax
    have h2a : 2 * na < 2 ^ 30 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnaMax (d_true rfl)) (d_true rfl)
    have h2b : 2 * nb < 2 ^ 30 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnbMax (d_true rfl)) (d_true rfl)
    have hpB := bv64_ptr_mul8 st.scratchPtr (k := na) hna58
    have hpQ := bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb) hna58 hnb58
    have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 na * 8#64 =
        st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) := by
      rw [show (8#64 : BitVec 64) = 8 from rfl,
        bv64_ptr_add_mul8 st.scratchPtr (k1 := na + nb) (k2 := na)
          (Nat.lt_trans (Nat.add_lt_add hnaMax hnbMax) (d_true rfl)) hna58, nat_dm1]
    have hpTq : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) + BitVec.ofNat 64 nb * 8#64 =
        st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) := by
      rw [show (8#64 : BitVec 64) = 8 from rfl,
        bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + nb) (k2 := nb)
          (Nat.lt_trans (Nat.add_lt_add h2a
            (Nat.lt_trans hnbMax (d_true rfl : biMaxLimbs < 2 ^ 30))) (d_true rfl)) hnb58, nat_dm2]
    have hpTr : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) +
        BitVec.ofNat 64 na * 8#64 + 1#64 * 8#64 =
        st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1)) := by
      rw [show (8#64 : BitVec 64) = 8 from rfl,
        show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + 2 * nb) (k2 := na)
          (Nat.lt_trans (Nat.add_lt_add h2a h2b) (d_true rfl)) hna58,
        bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + 2 * nb + na) (k2 := 1)
          (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add h2a h2b)
            (Nat.lt_trans hnaMax (d_true rfl : biMaxLimbs < 2 ^ 30))) (d_true rfl)) (d_true rfl),
        Nat.add_assoc, nat_dm3]
    unfold BiPool.At at hm; rw [hsp7] at hm; unfold scr7 at hm
    refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, s1, _, hwf, hda, Nat.le_of_eq hs1.symm,
      by unfold BiPool.LimbsAt at hm; fperm hm, ?_⟩
    intro aBuf m2 haLen haVal _ hm2
    have hpB' : st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * na) := hpB
    refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨st, zb, s2, _, hwf, hdb, Nat.le_of_eq hs2.symm, by rw [hpB']; fperm hm2, ?_⟩
    intro bBuf m3 hbLen hbVal hbTop hm3; rw [hpB'] at hm3
    have hpQ' : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
        BitVec.ofNat 64 (biLimbs zb) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) := hpQ
    have hpR' : st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) +
        BitVec.ofNat 64 (biLimbs za) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) := hpR
    have hpTq' : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) +
        BitVec.ofNat 64 (biLimbs zb) * (8 : BitVec 64) =
        st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) := hpTq
    have hpTr' : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) +
        BitVec.ofNat 64 (biLimbs za) * (8 : BitVec 64) + (1 : BitVec 64) * 8 =
        st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1)) := hpTr
    have haL : aBuf.length = na := haLen.trans hs1; have hbL : bBuf.length = nb := hbLen.trans hs2
    refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨aBuf, bBuf, s3, s4, _,
      by rw [hnaToNat]; exact hnaPos, by rw [hnbToNat]; exact hnbPos,
      by rw [hnaToNat, haL]; exact Nat.le_refl _, by rw [hnbToNat, hbL]; exact Nat.le_refl _,
      by rw [hnaToNat, hs3]; exact Nat.le_refl _, by rw [hnbToNat, hs4]; exact Nat.le_refl _,
      by rw [hnbToNat]; exact hbTop hnbPos,
      by rw [hpB', hpQ', hpR']; fperm hm3, ?_⟩
    intro qBuf rBuf m4 hqBufLen hrBufLen hqBufVal hrBufVal hm4
    have hqL : qBuf.length = na := hqBufLen.trans hs3
    have hrL : rBuf.length = nb := hrBufLen.trans hs4
    rw [hpB', hpQ', hpR'] at hm4; rw [hnaToNat, hnbToNat, haVal, hbVal] at hqBufVal hrBufVal
    refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
    refine ⟨qBuf, _, by rw [hnaToNat, hqL]; exact Nat.le_refl _, by rw [hpB', hpQ']; fperm hm4, ?_⟩
    refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
    refine ⟨rBuf, _, by rw [hnbToNat, hrL]; exact Nat.le_refl _,
      by rw [hpB', hpQ', hpR']; fperm hm4, ?_⟩
    rw [hnaToNat, hnbToNat]; have hanegEq := bi_oom_bv64_hdr_sign_bit (z := za) hnaMax
    have hbnegEq := bi_oom_bv64_hdr_sign_bit (z := zb) hnbMax
    have hm4Clean : (BiPool.LimbsAt pool st ⋆
        scr7 st.scratchPtr na nb aBuf bBuf qBuf rBuf s5 s6 s7 ⋆
        optCell64 remOut oldRem ⋆ R) m4 := by
      unfold BiPool.LimbsAt scr7; fperm hm4
    have hanegEq' : BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) &&& 1 =
        if za < 0 then 1#64 else 0#64 := hanegEq
    have hbnegEq' : BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) &&& 1 =
        if zb < 0 then 1#64 else 0#64 := hbnegEq
    fsteps_straight; dsimp only [lift2, Arg.val]
    rw [hpB', hpQ', hpR', hpTq', hpTr', hanegEq', hbnegEq']
    exact bi_divmod_oom_adjust_wp hAdd1 hSub hPackOom hwf hbNe0 hnaMax hnbMax
      haL hbL hqL hrL hs5 hs6 hs7 hbVal hqBufVal hrBufVal hm4Clean hQ

private theorem bi_gcd_oom_loop_wp {Γ : Env} (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec)
    {pool : BitVec 64} {st : PoolState} {za zb : Int}
    {u0Buf v0Buf s3 s4 s5 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost} (hwf : st.Wf) (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaMax : biLimbs za < biMaxLimbs) (hnbMax : biLimbs zb < biMaxLimbs)
    (hu0L : u0Buf.length = max (biLimbs za) (biLimbs zb))
    (hv0L : v0Buf.length = max (biLimbs za) (biLimbs zb))
    (hs3 : s3.length = max (biLimbs za) (biLimbs zb))
    (hs4 : s4.length = max (biLimbs za) (biLimbs zb))
    (hs5 : 4 * max (biLimbs za) (biLimbs zb) + s5.length = st.scratch.length)
    (hu0Val : limbsVal (u0Buf.take (biLimbs za)) = za.natAbs)
    (hv0Val : limbsVal (v0Buf.take (biLimbs zb)) = zb.natAbs)
    (hv0Top : 0 < biLimbs zb → v0Buf[biLimbs zb - 1]! ≠ 0#64)
    (hm3 : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr u0Buf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * max (biLimbs za) (biLimbs zb))) v0Buf ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * max (biLimbs za) (biLimbs zb)))) s3 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * max (biLimbs za) (biLimbs zb)))) s4 ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * max (biLimbs za) (biLimbs zb)))) s5 ⋆
      R) m3)
    (hQ : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int)) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
    let pV := st.scratchPtr + BitVec.ofNat 64 (8 * maxn)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
            (Arg.var p.snd.fst, Arg.imm 0, ())) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
              (Arg.var st.scratchPtr, Arg.var p.fst, Arg.var pV, Arg.var p.snd.fst,
                Arg.var pQ, Arg.var pR, ()) fun _ =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
              (Arg.var pR, Arg.var p.snd.fst, ()) fun pnr =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
              (Arg.var st.scratchPtr, Arg.var pV, Arg.var p.snd.fst, ()) fun _ =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
              (Arg.var pV, Arg.var pR, Arg.var pnr.fst, ()) fun _ =>
            Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var pnr.fst, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
              (Arg.var pool, Arg.imm 0, Arg.var st.scratchPtr, Arg.var p.fst, ()) fun pres =>
            Expr.ret (Arg.var pres.fst, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 na), Arg.var (BitVec.ofNat 64 nb), ()))
      m3 := by
  open Classical in
  dsimp only; let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf3 := hwf.2.2; have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := bv64_biMax_tn hnaMax
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax
  refine wp_loop_inv
    (fun puv ml =>
      ∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
        uBuf.length = maxn ∧ vBuf.length = maxn ∧ qBuf.length = maxn ∧ rBuf.length = maxn ∧
        0 < puv.1.toNat ∧ puv.1.toNat ≤ maxn ∧ puv.2.1.toNat ≤ maxn ∧
        (0 < puv.2.1.toNat → vBuf[puv.2.1.toNat - 1]! ≠ 0#64) ∧
        Nat.gcd (limbsVal (uBuf.take puv.1.toNat)) (limbsVal (vBuf.take puv.2.1.toNat)) =
          Nat.gcd za.natAbs zb.natAbs ∧
        (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R) ml)
    (fun puv ml =>
      if h : ∃ vBuf : List (BitVec 64), vBuf.length = maxn ∧ puv.2.1.toNat ≤ maxn ∧
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆ fun _ => True) ml then
        limbsVal ((Classical.choose h).take puv.2.1.toNat)
      else 0) ?_ ?_
  · intro J hJ; fsteps_straight
    refine hJ (BitVec.ofNat 64 na, BitVec.ofNat 64 nb, ()) m3
      ⟨u0Buf, v0Buf, s3, s4, hu0L, hv0L, hs3, hs4,
       hnaToNat.symm ▸ hnaPos, hnaToNat.symm ▸ Nat.le_max_left na nb,
       hnbToNat.symm ▸ Nat.le_max_right na nb,
       fun _ => by rw [hnbToNat]; exact hv0Top hnbPos,
       by rw [hnaToNat, hnbToNat, hu0Val, hv0Val], hm3⟩
  · rintro J ⟨nuBv, nvBv, ⟨⟩⟩ ml ⟨uBuf, vBuf, qBuf, rBuf, huL, hvL, hqL, hrL, hnuPos, hnuLe,
      hnvLe, hvTop, hgcd, hml⟩ hBack
    dsimp only [Blocks.get_here] at hnuPos hnuLe hnvLe hvTop hgcd ⊢
    fbranch hnvGt hnv0
    · have hnvPos : 0 < nvBv.toNat := by simpa using hnvGt
      have hvPosVal : 0 < limbsVal (vBuf.take nvBv.toNat) :=
        limbsVal_pos_of_top hnvPos (hvL.symm ▸ hnvLe) (hvTop hnvPos)
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨uBuf, vBuf, qBuf, rBuf, _, hnuPos, hnvPos, huL.symm ▸ hnuLe, hvL.symm ▸ hnvLe,
        hqL.symm ▸ hnuLe, hrL.symm ▸ hnvLe, hvTop hnvPos, fperm% hml, ?_⟩
      intro qBuf' rBuf' m4 hq'L hr'L _ hr'Val hm4
      have hq'Max : qBuf'.length = maxn := hq'L.trans hqL
      have hr'Max : rBuf'.length = maxn := hr'L.trans hrL
      refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
      refine ⟨rBuf', _, hr'Max.symm ▸ hnvLe, fperm% hm4, ?_⟩
      let nr := trimLenLoop rBuf' nvBv.toNat
      have hnrLe : nr ≤ nvBv.toNat := trimLenLoop_le rBuf' nvBv.toNat
      have hnrMax : nr ≤ maxn := Nat.le_trans hnrLe hnvLe
      have hnrToNat : (BitVec.ofNat 64 nr).toNat = nr :=
        bv64_ofNat_tn (Nat.lt_of_le_of_lt hnrLe nvBv.isLt)
      have hnrVal : limbsVal (rBuf'.take nr) =
          limbsVal (uBuf.take nuBv.toNat) % limbsVal (vBuf.take nvBv.toNat) :=
        (limbsVal_trimLenLoop rBuf' nvBv.toNat (hr'Max.symm ▸ hnvLe)).trans hr'Val
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine ⟨uBuf, vBuf, _, huL.symm ▸ hnvLe, hvL.symm ▸ hnvLe, fperm% hm4, ?_⟩
      intro m5 hm5; let uBuf' := vBuf.take nvBv.toNat ++ uBuf.drop nvBv.toNat
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine ⟨vBuf, rBuf', _, by rw [hnrToNat, hvL]; exact hnrMax,
        by rw [hnrToNat, hr'Max]; exact hnrMax, fperm% hm5, ?_⟩
      intro m6 hm6; let vBuf' := rBuf'.take nr ++ vBuf.drop nr
      have hu'L : uBuf'.length = maxn := list_take_append_drop_len hvL huL hnvLe
      have hv'L : vBuf'.length = maxn := list_take_append_drop_len hr'Max hvL hnrMax
      have hu'Tk : uBuf'.take nvBv.toNat = vBuf.take nvBv.toNat := by
        dsimp only [uBuf']
        rw [List.take_append_of_le_length
            (Nat.le_of_eq (List.length_take_of_le (hvL.symm ▸ hnvLe)).symm),
          List.take_take, Nat.min_self]
      have hv'Tk : vBuf'.take nr = rBuf'.take nr := by
        dsimp only [vBuf']
        rw [List.take_append_of_le_length
          (Nat.le_of_eq (List.length_take_of_le (hr'Max.symm ▸ hnrMax)).symm),
          List.take_take, Nat.min_self]
      have hv'Top : 0 < nr → vBuf'[nr - 1]! ≠ 0#64 := fun hpos => by
        have h1 := getLast_take_ne_zero rBuf' nvBv.toNat hpos (hr'Max.symm ▸ hnvLe)
        have hltNr : nr - 1 < nr := Nat.sub_lt hpos Nat.zero_lt_one
        have htkLen : (rBuf'.take nr).length = nr := List.length_take_of_le (hr'Max.symm ▸ hnrMax)
        have hlt1 : nr - 1 < (rBuf'.take nr).length := htkLen.symm ▸ hltNr
        have hlt2 : nr - 1 < vBuf'.length := hv'L.symm ▸ Nat.lt_of_lt_of_le hltNr hnrMax
        have heq : vBuf'[nr - 1]! = (rBuf'.take nr).getLast! := by
          have h1' : vBuf'[nr - 1]! = (vBuf'.take nr)[nr - 1]! := by
            rw [getElem!_pos vBuf' (nr - 1) hlt2,
              getElem!_pos (vBuf'.take nr) (nr - 1) (by rw [hv'Tk]; exact hlt1), List.getElem_take]
          rw [h1', hv'Tk, getElem!_pos (rBuf'.take nr) (nr - 1) hlt1]
          have hne : rBuf'.take nr ≠ [] := by intro h; rw [h] at hlt1; simp at hlt1
          rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem]
          congr 1; rw [htkLen]
        rwa [heq]
      have huniq : ∀ (xs ys : List (BitVec 64)) (m0 : Mem 64),
          xs.length = maxn → ys.length = maxn →
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) xs ⋆ fun _ => True) m0 →
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) ys ⋆ fun _ => True) m0 →
          xs = ys := by
        intro xs ys m0 hx hy hmx hmy
        apply List.ext_getElem (hx.trans hy.symm); intro i h1 h2
        exact Option.some.inj ((loadVal_array64 h1 hmx).symm.trans (loadVal_array64 h2 hmy))
      have hmu_eq : ∀ (xs : List (BitVec 64)) (k : BitVec 64) (m0 : Mem 64),
          xs.length = maxn → k.toNat ≤ maxn →
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) xs ⋆ fun _ => True) m0 →
          (if h : ∃ vb : List (BitVec 64), vb.length = maxn ∧ k.toNat ≤ maxn ∧
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vb ⋆ fun _ => True) m0
           then limbsVal ((Classical.choose h).take k.toNat) else 0) =
          limbsVal (xs.take k.toNat) := by
        intro xs k m0 hxl hkl hmx
        have hex : ∃ vb : List (BitVec 64), vb.length = maxn ∧ k.toNat ≤ maxn ∧
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vb ⋆ fun _ => True) m0 :=
          ⟨xs, hxl, hkl, hmx⟩
        simp only [hex, ↓reduceDIte]; have hspec := Classical.choose_spec hex
        rw [huniq (Classical.choose hex) xs m0 hspec.1 hxl hspec.2.2 hmx]
      have hmlV : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
          fun _ => True) ml := by
        rw [sep_comm]; exact sep_mono (fun _ _ => trivial) (by rw [sep_comm]; fperm hml)
      have hm6V : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf' ⋆
          fun _ => True) m6 := by
        have h1 : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf' ⋆
            (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf' ⋆
             array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
             array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
             array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)) m6 := by
          rw [hnrToNat] at hm6; fperm hm6
        rw [sep_comm]; exact sep_mono (fun _ _ => trivial) (by rw [sep_comm]; exact h1)
      fsteps_straight; refine hBack (nvBv, BitVec.ofNat 64 nr, ()) m6 ?_
        ⟨uBuf', vBuf', qBuf', rBuf', hu'L, hv'L, hq'Max, hr'Max, hnvPos, hnvLe,
         hnrToNat.symm ▸ hnrMax, fun h => by rw [hnrToNat] at h ⊢; exact hv'Top h,
         by rw [hnrToNat, hu'Tk, hv'Tk, hnrVal, Nat.gcd_comm (limbsVal (vBuf.take nvBv.toNat)),
            ← Nat.gcd_rec, Nat.gcd_comm, hgcd],
         by rw [hnrToNat] at hm6; fperm hm6⟩
      rw [hmu_eq vBuf' (BitVec.ofNat 64 nr) m6 hv'L (hnrToNat.symm ▸ hnrMax) hm6V,
        hmu_eq vBuf nvBv ml hvL hnvLe hmlV, hnrToNat, hv'Tk, hnrVal]
      exact Nat.mod_lt _ hvPosVal
    · have hnvEq0 : nvBv.toNat = 0 := Nat.eq_zero_of_le_zero hnv0
      have huVal : limbsVal (uBuf.take nuBv.toNat) = Nat.gcd za.natAbs zb.natAbs := by
        rw [hnvEq0, List.take_zero] at hgcd; simpa [limbsVal] using hgcd
      refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, uBuf,
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
        hwf, Or.inl rfl, huL.symm ▸ hnuLe, fperm% hml, ?_⟩
      dsimp only; intro res st' m' hwf' hExt hscrEq hres hm'; fsteps_straight
      simp only [huVal] at hres; let scr' := uBuf ++ vBuf ++ qBuf ++ rBuf ++ s5
      have hscr'Len : scr'.length = st.scratch.length := by
        simp only [scr', List.length_append, huL, hvL, hqL, hrL, nat_2m, nat_3m, nat_4m]; exact hs5
      let st'' : PoolState := { st' with scratch := scr' }
      have hwf'' : st''.Wf := ⟨hwf'.1, hwf'.2.1, by dsimp [st'']; rw [hscr'Len]; exact hwf3⟩
      have hExt'' : st.Extends st'' :=
        ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp [st'']; exact hscr'Len, hExt.2.2.2.2.1,
          hExt.2.2.2.2.2⟩
      have hres'' :
          res = 0#64 ∨ BigInt.Denotes st'' res (Nat.gcd za.natAbs zb.natAbs : Int) := by
        rcases hres with rfl | hd
        · exact Or.inl rfl
        · right; exact BigInt.Denotes.mono
            ⟨rfl, rfl, rfl, by simp only [st'', hscr'Len], Nat.le_refl _, rfl⟩ hd
      refine hQ res st'' m' hwf'' hExt'' hres'' ?_
      unfold BiPool.At; unfold BiPool.LimbsAt at hm' ⊢; dsimp only [st'']; rw [hExt.2.1, hscr'Len]
      have hjn := array64_join5_oom st.scratchPtr uBuf vBuf qBuf rBuf s5
        maxn maxn maxn maxn huL hvL hqL hrL
      rw [nat_2m, nat_3m, nat_4m] at hjn
      have hsc_eq : st'.scratch.length = st.scratch.length := hExt.2.2.2.1
      rw [hsc_eq, hExt.2.1] at hm'; rw [← hjn]; fperm hm'

theorem bi_gcd_oom_wp (Γ : Env) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec) (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, biGcdOomSpec xs m Q X → Func.wp Γ bi_gcd.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have hoom : Q (0#64, ()) m := hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  dsimp only [Func.wp, bi_gcd, bi_gcd_body]
  fbranch ha1 haNe1
  · have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp ha1
    fbranch hb1 hbNe1
    · have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb1
      fsteps_straight; exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
        (Or.inr (by
          rw [ha0, hb0]; simp [Int.natAbs_zero]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩)) hm
    · refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
      intro J hJ
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
      fbranch hnegB hnnB
      · have hlt : zb < 0 := by
          by_cases h : zb < 0
          · exact h
          · simp [h] at hnegB
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
        have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -zb := by
          rw [ha0, Int.natAbs_zero, Nat.gcd_zero_left]; exact int_natAbs_of_neg hlt
        rw [← hgEq] at hres; exact hJ _ _ (hQ res st' m' hwf' hExt hres hm')
      · have hnn : ¬ zb < 0 := fun h => by simp [h] at hnnB
        have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = zb := by
          rw [ha0, Int.natAbs_zero, Nat.gcd_zero_left]
          exact Int.natAbs_of_nonneg (Int.not_lt.mp hnn)
        fsteps_straight; exact hJ _ _ (hQ b st m hwf (PoolState.Extends.refl st)
          (Or.inr (by rw [hgEq]; exact hdb)) hm)
  fbranch hb1 hbNe1
  · have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb1
    refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
    intro J hJ
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, R, hwf, hda, hm, ?_⟩
    fbranch hnegA hnnA
    · have hlt : za < 0 := by
        by_cases h : za < 0
        · exact h
        · simp [h] at hnegA
      refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, za, R, hwf, hda, hm, ?_⟩
      dsimp only; intro res st' m' hwf' hExt hres hm'; fsteps_straight
      have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -za := by
        rw [hb0, Int.natAbs_zero, Nat.gcd_zero_right]; exact int_natAbs_of_neg hlt
      rw [← hgEq] at hres; exact hJ _ _ (hQ res st' m' hwf' hExt hres hm')
    · have hnn : ¬ za < 0 := fun h => by simp [h] at hnnA
      have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = za := by
        rw [hb0, Int.natAbs_zero, Nat.gcd_zero_right]
        exact Int.natAbs_of_nonneg (Int.not_lt.mp hnn)
      fsteps_straight; exact hJ _ _ (hQ a st m hwf (PoolState.Extends.refl st)
        (Or.inr (by rw [hgEq]; exact hda)) hm)
  have haNe0 : za ≠ 0 := fun h => haNe1 ((BigInt.Denotes.eq_one_iff hda).mpr h)
  have hbNe0 : zb ≠ 0 := fun h => hbNe1 ((BigInt.Denotes.eq_one_iff hdb).mpr h)
  fbranch hodd hev
  · -- Inline Euclidean loop + `bi_from_mag1`
    have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
    rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
    · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
      · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
        refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
        · rintro _ ⟨u0, ⟨⟩⟩ m1 ⟨hm1Eq, hu0⟩; subst m1; dsimp only [Blocks.get_here]
          refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
          · rintro _ ⟨v0, ⟨⟩⟩ m2 ⟨hm2Eq, hv0⟩; subst m2; dsimp only [Blocks.get_here]
            fwhile_vars (μ := fun _ v => v.toNat)
              (inv := fun u v ml => m = ml ∧ Nat.gcd u.toNat v.toNat = Nat.gcd za.natAbs zb.natAbs)
            · rintro ⟨rfl, hgcd⟩
              fbranch hvNe0 hv0
              · have hvPos : 0 < v.toNat := bv64_ne_zero_toNat_pos hvNe0
                refine wp_urem_of hvNe0 ?_; fsteps_straight
                exact hBack v (u % v) m (by rw [BitVec.toNat_umod]; exact Nat.mod_lt u.toNat hvPos)
                  ⟨rfl, by
                    rw [BitVec.toNat_umod, Nat.gcd_comm v.toNat, ← Nat.gcd_rec,
                      Nat.gcd_comm, hgcd]⟩
              · have huEq : u.toNat = Nat.gcd za.natAbs zb.natAbs := by
                  rw [← hgcd, bv64_eq_zero_toNat hv0, Nat.gcd_zero_right]
                refine wp_call_spec hMag1Oom ?_; dsimp only [vals, Arg.val]
                unfold BiPool.At at hm
                refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
                  fperm% hm, ?_⟩
                dsimp only; intro res st' m' hwf' hExt hscr hres hm'; fsteps_straight
                simp only [huEq] at hres
                refine hQ res st' m' hwf' hExt hres ?_
                unfold BiPool.At; rw [hExt.2.1, hscr]; fperm hm'
            · fsteps_straight; exact hJ u0 v0 m ⟨rfl, by rw [hu0, hv0]⟩
          · exact bi_oom_inline_mag_join hbneg hbmag
        · exact bi_oom_inline_mag_join haneg hamag
      · exact absurd hib hni
    · exact absurd hia hni
  · -- General multi-limb Euclidean GCD path
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, za, R, hwf, hda, hm, ?_⟩
    refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
    have hnaToNat : (BitVec.ofNat 64 na).toNat = na := bv64_biMax_tn hnaMax
    have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := bv64_biMax_tn hnbMax; dsimp only
    fjoin_vars (inv := fun mx m1 => m = m1 ∧ mx = BitVec.ofNat 64 maxn)
    · rintro ⟨rfl, rfl⟩
      fbranch hmxGt hmxLe
      · exact hoom
      have hldScrC : loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
        unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
      have hmaxLt : maxn < biMaxLimbs := Nat.max_lt.mpr ⟨hnaMax, hnbMax⟩
      have hneedBv : (4#64 * BitVec.ofNat 64 maxn).toNat = 4 * maxn :=
        bv64_mul_tn (d_true rfl) (Nat.lt_trans hmaxLt (d_true rfl))
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmaxLt (d_true rfl)) (d_true rfl))
      fsteps_straight; refine wp_ld hldScrC ?_
      fbranch hscrLt hscrOk
      · exact hoom
      have hscr : 4 * maxn ≤ st.scratch.length := by
        rw [show (4 : BitVec 64) = 4#64 from rfl] at hscrOk
        rw [hneedBv, bv64_ofNat_tn (Nat.lt_trans hwf3 (d_true rfl))] at hscrOk; exact hscrOk
      have hldScrP : loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
        unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)
      fsteps_straight; refine wp_ld hldScrP ?_; let s1 := st.scratch.take maxn
      let s2 := (st.scratch.drop maxn).take maxn; let s3 := (st.scratch.drop (2 * maxn)).take maxn
      let s4 := (st.scratch.drop (3 * maxn)).take maxn; let s5 := st.scratch.drop (4 * maxn)
      have h4 : 3 * maxn + maxn ≤ st.scratch.length := by rw [nat_4m]; exact hscr
      have h3 : 2 * maxn + maxn ≤ st.scratch.length := by
        rw [nat_3m]; exact Nat.le_trans (Nat.le_add_right _ maxn) h4
      have h2 : maxn + maxn ≤ st.scratch.length := by
        rw [nat_2m]; exact Nat.le_trans (Nat.le_add_right _ maxn) h3
      have hs1 : s1.length = maxn :=
        List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ maxn) h2)
      have hs2 : s2.length = maxn := list_dt_len h2; have hs3 : s3.length = maxn := list_dt_len h3
      have hs4 : s4.length = maxn := list_dt_len h4
      have hs5 : 4 * maxn + s5.length = st.scratch.length := list_drop_add_len hscr
      have hsp5 : array64 st.scratchPtr st.scratch =
          (array64 st.scratchPtr s1 ⋆
           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5) := by
        have h := array64_split5_oom st.scratchPtr st.scratch maxn maxn maxn maxn
          (by rw [nat_2m, nat_3m, nat_4m]; exact hscr)
        simpa [s1, s2, s3, s4, s5, nat_2m, nat_3m, nat_4m] using h
      have hlimM : maxn < 2 ^ 58 := nat_biMax_lt58 hmaxLt
      have hpV := bv64_ptr_mul8 st.scratchPtr hlimM
      have hpQ : st.scratchPtr + BitVec.ofNat 64 (8 * maxn) + BitVec.ofNat 64 maxn * 8#64 =
          st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) := by
        rw [show (8#64 : BitVec 64) = 8 from rfl, bv64_ptr_add_mul8 st.scratchPtr hlimM hlimM,
          nat_2m]
      have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) + BitVec.ofNat 64 maxn * 8#64 =
          st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn)) := by
        rw [show (8#64 : BitVec 64) = 8 from rfl,
          bv64_ptr_add_mul8 st.scratchPtr
            (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmaxLt (d_true rfl)) (d_true rfl)) hlimM,
          nat_3m]
      unfold BiPool.At at hm; rw [hsp5] at hm
      refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
      refine ⟨st, za, s1, _, hwf, hda, hs1.symm ▸ Nat.le_max_left na nb,
        by unfold BiPool.LimbsAt at hm; fperm hm, ?_⟩
      intro u0Buf m2 hu0Len hu0Val _ hm2
      have hpV' : st.scratchPtr + BitVec.ofNat 64 maxn * (8 : BitVec 64) =
          st.scratchPtr + BitVec.ofNat 64 (8 * maxn) := hpV
      refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st, zb, s2, _, hwf, hdb, hs2.symm ▸ Nat.le_max_right na nb,
        by rw [hpV']; fperm hm2, ?_⟩
      intro v0Buf m3 hv0Len hv0Val hv0Top hm3; rw [hpV'] at hm3
      have hnu0 := bi_oom_bv64_hdr_limbs (z := za) hnaMax
      have hnv0 := bi_oom_bv64_hdr_limbs (z := zb) hnbMax
      have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
      have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
      -- Multi-limb Euclidean loop tracking `limbsVal (uBuf.take nu)`, `limbsVal (vBuf.take nv)`
      have hpQ' : st.scratchPtr + BitVec.ofNat 64 (8 * maxn) +
          BitVec.ofNat 64 maxn * (8 : BitVec 64) =
          st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) := hpQ
      have hpR' : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) +
          BitVec.ofNat 64 maxn * (8 : BitVec 64) =
          st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn)) := hpR
      dsimp only; fsteps_straight; dsimp only [lift2, Arg.val]; rw [hpV', hpQ', hpR', hnu0, hnv0]
      exact bi_gcd_oom_loop_wp hDiv hTrim hCopy hPackOom hwf haNe0 hbNe0 hnaMax hnbMax
        (hu0Len.trans hs1) (hv0Len.trans hs2) hs3 hs4 hs5 hu0Val hv0Val hv0Top
        (by unfold BiPool.LimbsAt; fperm hm3) hQ
    · fbranch hgt hle
      · rw [hnaToNat, hnbToNat] at hgt
        exact hJ (BitVec.ofNat 64 na) m
          ⟨rfl, by congr 1; exact (Nat.max_eq_left (Nat.le_of_lt hgt)).symm⟩
      · rw [hnaToNat, hnbToNat] at hle
        exact hJ (BitVec.ofNat 64 nb) m ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

theorem br_normalize_oom_wp (Γ : Env) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, brNormalizeOomSpec xs m Q X → Func.wp Γ br_normalize.body xs m Q X := by
  rintro ⟨pool, out, num, den, ⟨⟩⟩ m Q X ⟨st, zn, zd, R, hwf, hdn, hdd, hm, hQ⟩
  dsimp only [Func.wp, br_normalize, br_normalize_body]
  fbranch hd1 hdNe1
  · fsteps_straight; exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  have hzd : zd ≠ 0 := fun h => hdNe1 ((BigInt.Denotes.eq_one_iff hdd).mpr h)
  fbranch hn1 hnNe1
  · have hzn0 : zn = 0 := (BigInt.Denotes.eq_one_iff hdn).mp hn1
    change (BiPool.At pool st ⋆ Pair64Slot out ⋆ R) m at hm
    obtain ⟨hok0, hok1, hm2⟩ := Pair64Slot.store_cells (w0 := 1#64) (w1 := 3#64)
      (fperm% hm : (Pair64Slot out ⋆ (BiPool.At pool st ⋆ R)) m)
    refine wp_st_imm hok0 ?_; fsteps_straight; dsimp only; refine wp_st_imm hok1 ?_; fsteps_straight
    refine (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl hzd ?_
    have hmk : BigRat.mkNorm zn zd hzd = BigRat.zero := by
      rw [hzn0]; apply BigRat.ext <;>
        simp [BigRat.mkNorm, BigRat.zero, Nat.div_self (Int.natAbs_pos.mpr hzd)]
    rw [hmk]; exact br_pack_at (BigInt.Denotes.zero st) (BigInt.Denotes.one st) (fperm% hm2)
  -- Sign normalization join: `(num1, den1)` with `d' > 0` and `mkNorm n' d' = mkNorm zn zd`
  fjoin_vars (inv := fun num1 den1 m1 =>
    ∃ (st1 : PoolState) (n' d' : Int) (hd'Pos : 0 < d'),
      st1.Wf ∧ st.Extends st1 ∧
      BigInt.Denotes st1 num1 n' ∧ BigInt.Denotes st1 den1 d' ∧
      BigRat.mkNorm n' d' (Int.ne_of_gt hd'Pos) = BigRat.mkNorm zn zd hzd ∧
      (BiPool.At pool st1 ⋆ BigRat.Slot out ⋆ R) m1)
  · rintro ⟨st1, n', d', hd'Pos, hwf1, hExt1, hdn1, hdd1, hmkEq, hm1⟩
    fbranch hd1' hdNe1'
    · have hd'1 : d' = 1 := (BigInt.Denotes.eq_three_iff hdd1).mp hd1'
      change (BiPool.At pool st1 ⋆ Pair64Slot out ⋆ R) m1 at hm1
      obtain ⟨hok0, hok1, hm2⟩ := Pair64Slot.store_cells (w0 := num1) (w1 := 3#64)
        (fperm% hm1 : (Pair64Slot out ⋆ (BiPool.At pool st1 ⋆ R)) m1)
      dsimp only; refine wp_st hok0 ?_; fsteps_straight; dsimp only
      refine wp_st_imm hok1 ?_; fsteps_straight
      refine (hQ 1#64 st1 _ (Or.inr rfl) hwf1 hExt1).1 rfl hzd ?_
      have hmk1 : BigRat.mkNorm zn zd hzd = BigRat.ofInt n' := by
        rw [← hmkEq]; apply BigRat.ext <;>
          simp [BigRat.mkNorm, BigRat.ofInt, hd'1, show ¬ (1 : Int) < 0 from d_true rfl]
      rw [hmk1]; exact br_pack_at hdn1 (BigInt.Denotes.one st1) (fperm% hm2)
    · refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, n', d', BigRat.Slot out ⋆ R, hwf1, hdn1, hdd1, fperm% hm1, ?_⟩
      dsimp only; intro g st2 m2 hwf2 hExt12 hgRes hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      fbranch hg0 hgNe
      · fsteps_straight; exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hm2)
      have hgDen : BigInt.Denotes st2 g (Nat.gcd n'.natAbs d'.natAbs : Int) := by
        rcases hgRes with h | h
        · exact absurd h hgNe
        · exact h
      let gNat := Nat.gcd n'.natAbs d'.natAbs
      have hgPos : 0 < gNat :=
        Nat.gcd_pos_of_pos_right n'.natAbs (Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos))
      fbranch hg1 hgNe1
      · have hgEq1 : gNat = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hgDen).mp hg1)
        change (BiPool.At pool st2 ⋆ (Pair64Slot out ⋆ R)) m2 at hm2
        obtain ⟨hok0, hok1, hm3⟩ := Pair64Slot.store_cells (w0 := num1) (w1 := den1)
          (fperm% hm2 : (Pair64Slot out ⋆ (BiPool.At pool st2 ⋆ R)) m2)
        refine wp_st hok0 ?_; fsteps_straight; dsimp only; refine wp_st hok1 ?_; fsteps_straight
        refine (hQ 1#64 st2 _ (Or.inr rfl) hwf2 hExt02).1 rfl hzd ?_
        have hmk1 : BigRat.mkNorm zn zd hzd =
            ⟨n', d'.natAbs, Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos),
              by simpa [gNat] using hgEq1⟩ := by
          rw [← hmkEq]; apply BigRat.ext <;>
            simp [BigRat.mkNorm, Int.not_lt.mpr (Int.le_of_lt hd'Pos),
              show Nat.gcd n'.natAbs d'.natAbs = 1 from hgEq1]
        rw [hmk1]; exact br_pack_at (BigInt.Denotes.mono hExt12 hdn1)
          (by simpa [Int.natAbs_of_nonneg (Int.le_of_lt hd'Pos)] using
            BigInt.Denotes.mono hExt12 hdd1)
          (fperm% hm3)
      · refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, n', (gNat : Int), 0#64, BigRat.Slot out ⋆ R, hwf2,
          BigInt.Denotes.mono hExt12 hdn1, hgDen,
          by unfold optCell64; simp; fperm hm2, ?_⟩
        dsimp only; intro nq _ st3 m3 hwf3 hExt23 hnqRes hm3
        have hExt03 := PoolState.Extends.trans hExt02 hExt23; unfold optCell64 at hm3
        simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
        fbranch hnq0 hnqNe
        · fsteps_straight; exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hm3)
        have hnqDen : BigInt.Denotes st3 nq (n'.ediv (gNat : Int)) := by
          rcases hnqRes with h | h
          · exact absurd h hnqNe
          · exact h.2.1
        refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, d', (gNat : Int), 0#64, BigRat.Slot out ⋆ R, hwf3,
          BigInt.Denotes.mono (PoolState.Extends.trans hExt12 hExt23) hdd1,
          BigInt.Denotes.mono hExt23 hgDen,
          by unfold optCell64; simp; fperm hm3, ?_⟩
        dsimp only; intro dq _ st4 m4 hwf4 hExt34 hdqRes hm4
        have hExt04 := PoolState.Extends.trans hExt03 hExt34; unfold optCell64 at hm4
        simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
        fbranch hdq0 hdqNe
        · fsteps_straight; exact (hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04).2 rfl (fperm% hm4)
        have hdqDen : BigInt.Denotes st4 dq (d'.ediv (gNat : Int)) := by
          rcases hdqRes with h | h
          · exact absurd h hdqNe
          · exact h.2.1
        change (BiPool.At pool st4 ⋆ emp ⋆ (Pair64Slot out ⋆ R)) m4 at hm4
        obtain ⟨hok0, hok1, hm5⟩ := Pair64Slot.store_cells (w0 := nq) (w1 := dq)
          (fperm% hm4 : (Pair64Slot out ⋆ (BiPool.At pool st4 ⋆ R)) m4)
        refine wp_st hok0 ?_; fsteps_straight; dsimp only; refine wp_st hok1 ?_; fsteps_straight
        refine (hQ 1#64 st4 _ (Or.inr rfl) hwf4 hExt04).1 rfl hzd ?_
        have ⟨hnumDiv, hdenDiv⟩ := BigRat.mkNorm_pos_div (n := n') hd'Pos
        have hnqEq : n'.ediv (gNat : Int) = (BigRat.mkNorm zn zd hzd).num := by
          rw [← hmkEq]; exact hnumDiv.symm
        have hdqEq : d'.ediv (gNat : Int) = ((BigRat.mkNorm zn zd hzd).den : Int) := by
          rw [← hmkEq]; exact hdenDiv.symm
        exact br_pack_at (hnqEq ▸ BigInt.Denotes.mono hExt34 hnqDen) (hdqEq ▸ hdqDen) (fperm% hm5)
  · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, zd, BigRat.Slot out ⋆ R, hwf, hdd, fperm% hm, ?_⟩
    fbranch hnegD hnnD
    · have hlt : zd < 0 := by
        by_cases h : zd < 0
        · exact h
        · simp [h] at hnegD
      refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zn, BigRat.Slot out ⋆ R, hwf, hdn, fperm% hm, ?_⟩
      dsimp only; intro num1 st1 m1 hwf1 hExt1 hn1Res hm1
      fbranch hn0 hnNe
      · fsteps_straight; exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)
      have hn1Den : BigInt.Denotes st1 num1 (-zn) := by
        rcases hn1Res with h | h
        · exact absurd h hnNe
        · exact h
      refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zd, BigRat.Slot out ⋆ R, hwf1, BigInt.Denotes.mono hExt1 hdd, hm1, ?_⟩
      dsimp only; intro den1 st2 m2 hwf2 hExt12 hd1Res hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      fbranch hd0 hdNe
      · fsteps_straight; exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hm2)
      have hd1Den : BigInt.Denotes st2 den1 (-zd) := by
        rcases hd1Res with h | h
        · exact absurd h hdNe
        · exact h
      fsteps_straight; refine hJ num1 den1 m2 ⟨st2, -zn, -zd, Int.neg_pos.mpr hlt, hwf2, hExt02,
        BigInt.Denotes.mono hExt12 hn1Den, hd1Den, BigRat.mkNorm_neg_eq hzd,
        fperm% hm2⟩
    · have hpos : 0 < zd := by
        by_cases h : zd < 0
        · simp [h] at hnnD
        · exact int_pos_of_ne_not_lt hzd h
      fsteps_straight
      exact hJ num den m ⟨st, zn, zd, hpos, hwf, PoolState.Extends.refl st, hdn, hdd, rfl, hm⟩

/-! ## 4. Closed Dual-Mode Segment Certificate (`bigNumOomSegCert`) & `bigNumOomMod_ok` -/

theorem bigNumOomSegCert : SegCert [] bigNumMod.fns bigNumOomSpecs := by
  intro Γ hDeps hOwn; have hOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hOwn
  have hOrigImpl : TableImpl Γ bigNumMod.fns bigNumSpecs := bigNumSegCert Γ hDeps hOrig
  have hBi := sat_biSpecs_of_bigNumSpecs hOrig; have hTrim := has_bn_trim_of_bi hBi
  have hCopy := has_bn_copy_of_bi hBi; have hCmp := has_bn_cmp_of_bi hBi
  have hAdd := has_bn_add_of_bi hBi; have hAdd1 := has_bn_add_one_of_bi hBi
  have hSub := has_bn_sub_of_bi hBi; have hMul := has_bn_mul_of_bi hBi
  have hDiv := has_bn_divmod_of_bi hBi; have hIsNeg := has_bi_is_neg hBi
  have hLen := has_bi_limb_len hBi; have hUnpack := has_bi_unpack_mag hBi
  have hMag1 := has_bi_from_mag1 hBi; have hMag1Oom := has_bi_from_mag1_oom hOwn
  have hPackOom := has_bi_pack_limbs_oom hOwn; have hFromOom := has_bi_from_i64_oom hOwn
  have hNegOom := has_bi_neg_oom hOwn; have hCoreOom := has_bi_add_core_oom hOwn
  have hGcdOom := has_bi_gcd_oom hOwn; have hDivOom := has_bi_divmod_oom hOwn
  simp only [TableImpl, bigNumMod, biLimbPrims, biCore_fns, brCore_fns,
    bigNumOomSpecs, bigNumSpecs, limbPrimSpecs, biCoreOomSpecs, biCoreSpecs, brCoreOomSpecs,
    brCoreSpecs, List.cons_append, List.nil_append] at hOrigImpl ⊢
  rcases hOrigImpl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h15.2 (bi_from_mag1_oom_wp Γ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h16.2 (bi_pack_limbs_oom_wp Γ hTrim hMag1 hMag1Oom hCopy)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h17.2 (bi_from_i64_oom_wp Γ hMag1 hMag1Oom)⟩,
    h18, h19,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h20.2 (bi_neg_oom_wp Γ hMag1 hMag1Oom hCopy)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h21.2
      (bi_add_core_oom_wp Γ hNegOom hLen hUnpack hAdd hCmp hSub hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h22.2 (bi_add_oom_wp Γ hFromOom hCoreOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h23.2 (bi_sub_oom_wp Γ hFromOom hCoreOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h24.2
      (bi_mul_oom_wp Γ hMag1Oom hLen hUnpack hMul hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h25.2
      (bi_divmod_oom_wp Γ hMag1Oom hLen hUnpack hDiv hTrim hAdd1 hSub hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h26.2
      (bi_gcd_oom_wp Γ hIsNeg hNegOom hMag1Oom hLen hUnpack hDiv hTrim hCopy hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h27.2
      (br_normalize_oom_wp Γ hIsNeg hNegOom hGcdOom hDivOom)⟩,
    h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, trivial⟩

theorem bigNumOomMod_ok : ModuleOk (Env.ofTable bigNumOomSpecs) bigNumMod :=
  ModuleOk.ofCanonicalSigs bigNumMod_checkAcyclic bigNumMod_allFns_wf bigNumOomSpecs_sigs
    (fun Γ hOwn => bigNumOomSegCert Γ (Env.Sat.nil Γ) hOwn)

#assert_std3 bigNumOomSegCert
#assert_std3 bigNumOomMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
