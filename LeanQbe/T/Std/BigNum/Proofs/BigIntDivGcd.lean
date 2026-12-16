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
import LeanQbe.T.Logic.LimbGrind
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proofs for `BigInt` DivMod & GCD (`Proofs/BigIntDivGcd.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_divmod`, `bi_gcd`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC

/-! ## Private Pointer, Slice, Arithmetic & Scratch-Join Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem int_pow2 (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih, Nat.pow_succ, Int.natCast_mul]; rfl
private theorem natAbs_le_pow62 {z : Int} (h : isInlineInt z) : z.natAbs ≤ 2 ^ 62 := by
  have hp := int_pow2 62
  by_cases hn : 0 ≤ z
  · exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hn, ← hp]; exact Int.le_of_lt h.2)
  · have h1 := Int.neg_le_neg h.1; rw [Int.neg_neg] at h1
    exact Int.ofNat_le.mp (by
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hn)), ← hp]; exact h1)
private theorem int_natAbs_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z :=
  Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)
private theorem int_natAbs_nn {z : Int} (h : ¬ z < 0) : (z.natAbs : Int) = z :=
  Int.natAbs_of_nonneg (Int.not_lt.mp h)
private theorem bi_qneg_bit (za zb : Int) :
    let qn := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (qn = 0#64 ∨ qn = 1#64) ∧
    ∀ m : Nat, (if qn = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)) := by
  dsimp only; by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte]
  · exact ⟨Or.inl rfl, fun _ => by simp only [show (1#64 ^^^ 1#64) = 0#64 from rfl,
      not_true_eq_false, ↓reduceIte, ne_eq]⟩
  · exact ⟨Or.inr rfl, fun _ => by simp only [show (1#64 ^^^ 0#64) = 1#64 from rfl,
      show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte, ne_eq,
      show (True = False) = False from d_true rfl, not_false_eq_true]⟩
  · exact ⟨Or.inr rfl, fun _ => by simp only [show (0#64 ^^^ 1#64) = 1#64 from rfl,
      show (1#64 = 0#64) = False from d_true rfl, ↓reduceIte, ne_eq,
      show (False = True) = False from d_true rfl, not_false_eq_true]⟩
  · exact ⟨Or.inl rfl, fun _ => by simp only [show (0#64 ^^^ 0#64) = 0#64 from rfl,
      not_true_eq_false, ↓reduceIte, ne_eq]⟩
private theorem le_of_le_eq {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1
private theorem lt_pow64_of_le_limit {a n : Nat} (h1 : a ≤ n) (h2 : n ≤ biOpLimbLimit) :
    a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (d_true rfl)
private theorem lt_pow58_of_le_limit {n : Nat} (h : n ≤ biOpLimbLimit) : n < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (d_true rfl)
private theorem lt_max_of_le_limit {a n : Nat} (h1 : a ≤ n) (h2 : n ≤ biOpLimbLimit) :
    a < biMaxLimbs := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (d_true rfl)
private theorem ofNat_toNat_lim {a n : Nat} (h1 : a ≤ n) (h2 : n ≤ biOpLimbLimit) :
    (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_le_limit h1 h2)]
private theorem le_add1_of_le {l0 l1 a b : Nat} (h1 : l1 ≤ l0 + a + 1) (ha : a ≤ b) :
    l1 ≤ l0 + (b + 1) := by
  rw [← Nat.add_assoc]; exact Nat.le_trans h1 (Nat.succ_le_succ (Nat.add_le_add_left ha l0))
private theorem le_add2_of_steps {l0 l1 l2 a b na nb : Nat}
    (h1 : l1 ≤ l0 + a + 1) (h2 : l2 ≤ l1 + b + 1) (ha : a ≤ na) (hb : b ≤ nb) :
    l2 ≤ l0 + (na + nb + 2) := by
  have h1' := Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left ha l0) 1)
  have h2' := Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add h1' hb) 1)
  rwa [Nat.add_right_comm (l0 + na) 1 nb, Nat.add_assoc (l0 + na + nb) 1 1,
    Nat.add_assoc l0 na nb, Nat.add_assoc l0 (na + nb) 2] at h2'
private theorem free_after_step {l0 l1 cap a b : Nat} (h0 : l0 ≤ cap) (h1 : l1 ≤ l0 + a)
    (hf : a + b ≤ cap - l0) : b ≤ cap - l1 :=
  Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left h1 b) (by
    rw [Nat.add_comm b (l0 + a), Nat.add_assoc, Nat.add_comm l0 (a + b)]
    exact (Nat.le_sub_iff_add_le h0).mp hf))
private theorem free_after_pack {l0 l1 cap a na nb : Nat} (h0 : l0 ≤ cap)
    (h1 : l1 ≤ l0 + a + 1) (ha : a ≤ na) (hf : na + nb + 2 ≤ cap - l0) : nb + 1 ≤ cap - l1 :=
  free_after_step h0 (le_add1_of_le h1 ha) (by
    have heq : na + 1 + (nb + 1) = na + nb + 2 := by
      rw [← Nat.add_assoc, Nat.add_right_comm na 1 nb, Nat.add_assoc (na + nb) 1 1]
    rwa [heq])
private theorem take_len_of_add_le {α : Type} {xs : List α} {k1 k2 : Nat}
    (h : k1 + k2 ≤ xs.length) : ((xs.drop k1).take k2).length = k2 := by
  rw [List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm k1 k2 ▸ h))]
private theorem add_drop_len {α : Type} {xs : List α} {k : Nat} (h : k ≤ xs.length) :
    k + (xs.drop k).length = xs.length := by rw [List.length_drop, Nat.add_sub_of_le h]
private theorem splice_len {α : Type} {a b : List α} {k n : Nat}
    (ha : a.length = n) (hb : b.length = n) (hk : k ≤ n) : (a.take k ++ b.drop k).length = n := by
  rw [List.length_append, List.length_take, List.length_drop, ha, hb,
    Nat.min_eq_left hk, Nat.add_sub_of_le hk]
private theorem splice_take {α : Type} {a b : List α} {k : Nat} (hk : k ≤ a.length) :
    (a.take k ++ b.drop k).take k = a.take k := by
  rw [List.take_append_of_le_length
      (by rw [List.length_take, Nat.min_eq_left hk]; exact Nat.le_refl k),
    List.take_take, Nat.min_self]
private theorem splice_getElem_last {a b : List (BitVec 64)} {k n : Nat}
    (ha : a.length = n) (hb : b.length = n) (hpos : 0 < k) (hk : k ≤ n) :
    (a.take k ++ b.drop k)[k - 1]! = a[k - 1]! := by
  have hk1 := Nat.sub_lt hpos Nat.zero_lt_one; have hltN := Nat.lt_of_lt_of_le hk1 hk
  have hlt : k - 1 < (a.take k).length :=
    by rw [List.length_take, ha, Nat.min_eq_left hk]; exact hk1
  rw [getElem!_pos _ _ (by rw [splice_len ha hb hk]; exact hltN),
    getElem!_pos _ _ (ha ▸ hltN), List.getElem_append_left hlt, List.getElem_take]
private theorem scr7_off1 (na nb : Nat) : na + nb + na = 2 * na + nb := by
  rw [Nat.add_right_comm, ← Nat.two_mul]
private theorem scr7_off2 (na nb : Nat) : 2 * na + nb + nb = 2 * na + 2 * nb := by
  rw [Nat.add_assoc, ← Nat.two_mul]
private theorem scr7_off3 (na nb : Nat) : 2 * na + 2 * nb + (na + 1) = 3 * na + 2 * nb + 1 := by
  rw [← Nat.add_assoc, Nat.add_right_comm (2 * na), ← Nat.succ_mul 2]
private theorem scr7_off4 (na nb : Nat) : 3 * na + 2 * nb + 1 + nb = 3 * na + 3 * nb + 1 := by
  rw [Nat.add_right_comm (3 * na + 2 * nb) 1 nb, Nat.add_assoc (3 * na), ← Nat.succ_mul 2]
private theorem array64_split5 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 : Nat)
    (hk : k1 + k2 + k3 + k4 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) (xs.drop (k1 + k2 + k3 + k4))) := by
  rw [array64_split4 a xs k1 k2 k3 (Nat.le_trans (Nat.le_add_right _ k4) hk)]
  have hk4 : k4 ≤ (xs.drop (k1 + k2 + k3)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ k4 ▸ hk)
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3)) k4 hk4,
    ptr_add_nat_bn, List.drop_drop, ← Nat.mul_add]; sep_perm
private theorem array64_join5 (a : BitVec 64) (s1 s2 s3 s4 s5 : List (BitVec 64))
    (k1 k2 k3 k4 : Nat) (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3)
    (h4 : s4.length = k4) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5) := by
  rw [array64_append, show (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 by
    simp only [List.length_append, h1, h2, h3, h4], ← array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3]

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
  rw [array64_split6 a xs k1 k2 k3 k4 k5 (Nat.le_trans (Nat.le_add_right _ k6) hk)]
  have hk6 : k6 ≤ (xs.drop (k1 + k2 + k3 + k4 + k5)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ k6 ▸ hk)
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
    (xs.drop (k1 + k2 + k3 + k4 + k5)) k6 hk6, ptr_add_nat_bn, List.drop_drop, ← Nat.mul_add]
  sep_perm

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

private theorem bv64_hdr_sign_bit {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  by_cases h : z < 0 <;> simp only [h, ↓reduceIte]
  · exact (bv64_hdr_decode (neg := 1) hn (d_true rfl)).1
  · exact (bv64_hdr_decode (neg := 0) hn (d_true rfl)).1

private theorem bv64_hdr_limbs {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) >>> 1) = BitVec.ofNat 64 n := by
  by_cases h : z < 0 <;> simp only [h, ↓reduceIte]
  · exact (bv64_hdr_decode (neg := 1) hn (d_true rfl)).2
  · exact (bv64_hdr_decode (neg := 0) hn (d_true rfl)).2

private abbrev scratch7 (p : BitVec 64) (na nb : Nat)
    (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p s1 ⋆
  array64 (p + BitVec.ofNat 64 (8 * na)) s2 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7

private abbrev scratch5 (p : BitVec 64) (maxn : Nat)
    (s1 s2 s3 s4 s5 : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p s1 ⋆
  array64 (p + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (4 * maxn))) s5

private theorem bipool_at_repack_opt {pool : BitVec 64} {st : PoolState}
    {scr' : List (BitVec 64)} {Opt R : Mem 64 → Prop} {m : Mem 64}
    (hlen : scr'.length = st.scratch.length)
    (hm : (BiPool.LimbsAt pool st ⋆ Opt ⋆ array64 st.scratchPtr scr' ⋆ R) m) :
    (BiPool.At pool { st with scratch := scr' } ⋆ Opt ⋆ R) m := by
  have hL : BiPool.LimbsAt pool { st with scratch := scr' } = BiPool.LimbsAt pool st := by
    unfold BiPool.LimbsAt; dsimp only; rw [hlen]
  unfold BiPool.At; rw [hL]; fperm hm

private theorem repack_scratch_ok {st st1 : PoolState} {scr' : List (BitVec 64)}
    (hwf3 : st.scratch.length < 2 ^ 58) (hwf1 : st1.Wf)
    (hExt : st.Extends st1) (hscr : st1.scratch = st.scratch)
    (hlen : scr'.length = st.scratch.length) :
    let st'' : PoolState := { st1 with scratch := scr' }
    st''.Wf ∧ st.Extends st'' ∧ st1.Extends st'' :=
  ⟨⟨hwf1.1, hwf1.2.1, by dsimp only; rw [hlen]; exact hwf3⟩,
   ⟨hExt.1, hExt.2.1, hExt.2.2.1, hlen, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩,
   ⟨rfl, rfl, rfl, by dsimp only; rw [hlen, hscr], Nat.le_refl _, rfl⟩⟩

private noncomputable abbrev divmodPackRetExpr (pool remOut qNeg qPtr qLen rPtr rLen :
    Arg Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
    (pool, qNeg, qPtr, qLen, PUnit.unit) fun pq =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
    (Arg.var pq.fst, Arg.imm 0, PUnit.unit)) fun p0 =>
  Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
    (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var pq.fst, PUnit.unit)) Blocks.nil)
      fun Js =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
      (remOut, Arg.imm 0, PUnit.unit)) fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (pool, Arg.imm 0, rPtr, rLen, PUnit.unit) fun pr =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
        (Arg.var pr.fst, Arg.imm 0, PUnit.unit)) fun p2 =>
      Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
        (Expr.store (Arg.var pr.fst) remOut
          (Expr.jump Js.fst (Arg.var pr.fst, PUnit.unit))))
      (Expr.jump Js.fst (Arg.imm 1, PUnit.unit)))

private c0_subexpr! bi_divmod_general_sub from bi_divmod_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! bi_divmod_general_work_sub from bi_divmod_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_call "bi_unpack_mag"]

private c0_subexpr! bi_divmod_neg_adjust_sub from bi_divmod_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr! bi_divmod_inline_sub from bi_divmod_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_group, body 0, letSkip 2]

private c0_subexpr! bi_gcd_general_sub from bi_gcd_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! bi_gcd_loop_sub from bi_gcd_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_group]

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
          rw [hneg] at hc; simp only [h, ↓reduceIte] at hc; exact absurd hc (d_true rfl)
        exact ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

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
        scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m' →
        (BiPool.LimbsAt pool st ⋆ array64 qPtr qXs ⋆ optCell64 remOut oldRem ⋆ Rq) m')
    (hRejoinQ : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ optCell64 remOut w ⋆
         scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m')
    (hSplitR : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m')
    (hRejoinR : ∀ st2 m' w,
        (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m' →
        (BiPool.LimbsAt pool st2 ⋆ optCell64 remOut w ⋆
         scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m')
    (hm : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
        scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m)
    (hQ : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (divmodPackRetExpr (.var pool) (.var remOut) (.var qNeg) (.var qPtr)
      (.var (BitVec.ofNat 64 qLen)) (.var rPtr) (.var (BitVec.ofNat 64 rLen))) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf3 := hwf.2.2
  have hqLim : biLimbs (za.ediv zb) ≤ na := biLimbs_ediv_le za zb hbNe0
  have hrLim : biLimbs (za.emod zb) ≤ nb := biLimbs_emod_le za zb hbNe0
  have hqMax := lt_max_of_le_limit hqLim hnaLim
  have hrMax := lt_max_of_le_limit hrLim hnbLim
  have hqToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLenLt]
  have hrToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLenLt]
  have hfree' : na + nb + 2 ≤ st.limbs.length - st.len := hfree
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, hs1, hs2, hs3, hs4, hs5, hs6]
    rw [scr7_off1, scr7_off2, scr7_off3, scr7_off4]; exact hs7
  have hjn' : scratch7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 = array64 st.scratchPtr scr' := by
    have hjn := array64_join7 st.scratchPtr s1 s2 s3 s4 s5 s6 s7 na nb na nb (na + 1) nb
      hs1 hs2 hs3 hs4 hs5 hs6
    rw [scr7_off1, scr7_off2, scr7_off3, scr7_off4, ← hscr'Def] at hjn; exact hjn
  have hmQ := hSplitQ m hm
  refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qXs, optCell64 remOut oldRem ⋆ Rq, hwf, hqNeg, by rw [hqToNat]; exact hqLenLe,
    by rw [hqToNat, hqVal]; exact hqMax,
    by rw [hqToNat, hqVal]; exact Nat.le_trans
         (Nat.add_le_add (Nat.le_trans hqLim (Nat.le_add_right na nb)) (d_true (p := 1 ≤ 2) rfl))
         hfree',
    by fperm hmQ, ?_⟩
  dsimp only; intro qh st1 m1 hwf1 hExt1 hlen1 hscr1 hqNe hqDen hm1
  rw [hqToNat, hqVal] at hlen1 hqDen
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ m' => Q (qh, ()) m') (fun _ _ _ h => h) ?_
      intro J hJ
      sym =>
        fsteps
        · ftactic =>
            have hremNe : remOut ≠ 0#64 := hc
            have h00 : ((0 : BitVec 64) = 0#64) = True := eq_true rfl
            have hm1R := hSplitR st1 m1 oldRem (by fperm hm1)
            refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, rXs, optCell64 remOut oldRem ⋆ Rr, hwf1, Or.inl rfl,
              by rw [hrToNat]; exact hrLenLe,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]; exact hrMax,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]
                 unfold PoolState.freeLimbs; rw [hExt1.2.2.1]
                 exact Nat.le_trans (Nat.succ_le_succ hrLim)
                   (free_after_pack hwf.1 hlen1 hqLim hfree'),
              by fperm hm1R, ?_⟩
            dsimp only; intro rh st2 m2 hwf2 hExt2 hlen2 hscr2 hrNe hrDen hm2
            simp only [hrToNat, hrVal, h00, ↓reduceIte] at hlen2 hrDen
            unfold optCell64 at hm2; simp only [hremNe, ↓reduceIte] at hm2
            sym =>
              fsteps
              ftactic =>
                rename_i m3 hm3
                have hm3Opt : (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆
                    optCell64 remOut rh ⋆ Rr) m3 := by
                  unfold optCell64; simp only [hremNe, ↓reduceIte]; fperm hm3
                have hm3Full := hRejoinR st2 m3 rh hm3Opt
                have hExt12 := PoolState.Extends.trans hExt1 hExt2
                have ⟨hwf'', hExt'', hExt2''⟩ :=
                  repack_scratch_ok hwf3 hwf2 hExt12 (hscr2.trans hscr1) hscr'Len
                apply hQ qh rh { st2 with scratch := scr' } m3 hwf'' hExt''
                  (by dsimp only; simp only [hremNe, ↓reduceIte]
                      exact le_add2_of_steps hlen1 hlen2 hqLim hrLim)
                  hqNe (BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt2'') hqDen)
                  (fun _ => ⟨hrNe, BigInt.Denotes.mono hExt2'' hrDen⟩) ?_
                rw [hjn', ← hExt12.2.1] at hm3Full
                exact bipool_at_repack_opt (hscr'Len.trans hExt12.2.2.2.1.symm) hm3Full
        · ftactic =>
            have hrem0 : remOut = 0#64 := hc
            have hm1Full := hRejoinQ st1 m1 oldRem (by fperm hm1)
            have ⟨hwf'', hExt'', hExt1''⟩ :=
              repack_scratch_ok hwf3 hwf1 hExt1 hscr1 hscr'Len
            apply hQ qh oldRem { st1 with scratch := scr' } m1 hwf'' hExt''
              (by dsimp only; simp only [hrem0, ↓reduceIte]; exact le_add1_of_le hlen1 hqLim)
              hqNe (BigInt.Denotes.mono hExt1'' hqDen) (fun h => absurd hrem0 h) ?_
            rw [hjn', ← hExt1.2.1] at hm1Full
            exact bipool_at_repack_opt (hscr'Len.trans hExt1.2.2.2.1.symm) hm1Full

private theorem bi_divmod_nonneg_pack_wp {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem qNeg : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {aBuf bBuf qBuf rBuf s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hqBit : qNeg = 0#64 ∨ qNeg = 1#64)
    (hqSignEq : ∀ m : Nat, (if qNeg = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)))
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hqLen : qBuf.length = biLimbs za) (hrLen : rBuf.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hqLenLe : qLen ≤ biLimbs za) (hrLenLe : rLen ≤ biLimbs zb)
    (hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs)
    (hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs)
    (hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0))
    (hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    wp Γ Q X (divmodPackRetExpr (.var pool) (.var remOut) (.var qNeg)
      (.var (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)))) (.var (BitVec.ofNat 64 qLen))
      (.var (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)))) (.var (BitVec.ofNat 64 rLen)))
      m4 := by
  let na := biLimbs za; let nb := biLimbs zb
  let ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  let Rq0 := array64 st.scratchPtr aBuf ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  let Rr0 := array64 st.scratchPtr aBuf ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  refine wp_divmod_pack_ret (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
    (s5 := s5) (s6 := s6) (s7 := s7) (qXs := qBuf) (rXs := rBuf) (Rq := Rq0) (Rr := Rr0)
    hPack hwf hbNe0 hqBit hnaLim hnbLim hfree haLen hbLen hqLen hrLen hs5 hs6 hs7
    (le_of_le_eq hqLenLe hqLen) (lt_pow64_of_le_limit hqLenLe hnaLim)
    (le_of_le_eq hrLenLe hrLen) (lt_pow64_of_le_limit hrLenLe hnbLim)
    (by rw [hqLenVal, hqSignEq]; simpa only [hnot, ↓reduceIte] using hediv.symm)
    (by rw [hrLenVal]; simpa only [hnot, ↓reduceIte] using hemod.symm)
    (fun _ hm' => by dsimp only [Rq0]; unfold scratch7 at hm'; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rq0] at hm'; unfold scratch7; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rq0] at hm'; dsimp only [Rr0]; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rr0] at hm'; unfold scratch7; fperm hm')
    hm4Clean hOk

private theorem bi_divmod_neg_adjust_wp {Γ : Env}
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {aBuf bBuf qBuf rBuf s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (haNeg : za < 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hqLen : qBuf.length = biLimbs za) (hrLen : rBuf.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hqLenLe : qLen ≤ biLimbs za) (hrLenLe : rLen ≤ biLimbs zb)
    (hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs)
    (hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs)
    (hrNe0 : za.natAbs % zb.natAbs ≠ 0)
    (hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 (8 * na)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))
    let pTq := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))
    let pTr := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))
    let qNegBv : BitVec 64 := 1#64 ^^^ (if zb < 0 then 1#64 else 0#64)
    wp Γ Q X (bi_divmod_neg_adjust_sub pool remOut (BitVec.ofNat 64 nb)
      pB pQ pR pTq pTr (BitVec.ofNat 64 qLen) (BitVec.ofNat 64 rLen) qNegBv) m4 := by
  dsimp only [bi_divmod_neg_adjust_sub]
  let na := biLimbs za; let nb := biLimbs zb
  let ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
  let ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  have hnbToNat := ofNat_toNat_lim (Nat.le_refl nb) hnbLim
  have hqLenToNat := ofNat_toNat_lim hqLenLe hnaLim
  have hrLenToNat := ofNat_toNat_lim hrLenLe hnbLim
  have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨haNeg, hrNe0⟩
  have hqNegEq : (1#64 : BitVec 64) ^^^ (if zb < 0 then 1#64 else 0#64) =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
    simp only [haNeg, ↓reduceIte]
  refine wp_call_spec hAdd1 ?_; dsimp only [vals, Arg.val]
  refine ⟨qBuf, s5,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
    by rw [hqLenToNat]; exact le_of_le_eq hqLenLe hqLen,
    by rw [hqLenToNat, hs5]; exact Nat.succ_le_succ hqLenLe,
    by rw [hqLenToNat]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_trans hqLenLe hnaLim))
         (d_true rfl),
    by unfold scratch7 at hm4Clean; fperm hm4Clean, ?_⟩
  dsimp only; intro tqBuf m5 htqLen htqTn htqVal hm5; clear hm4Clean
  rw [hqLenToNat, hqLenVal] at htqTn htqVal ⊢
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨bBuf, rBuf, s6,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
    by rw [hnbToNat]; exact Nat.le_of_eq hbLen.symm,
    by rw [hrLenToNat]; exact le_of_le_eq hrLenLe hrLen,
    by rw [hnbToNat, hs6]; exact Nat.le_refl _,
    by rw [hnbToNat, hrLenToNat, hbVal, hrLenVal]
       exact Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)),
    by fperm hm5, ?_⟩
  dsimp only; intro trBuf m6 htrLen htrTn htrVal hm6; clear hm5
  rw [hnbToNat, hrLenToNat, hbVal, hrLenVal] at htrTn htrVal ⊢; rw [hqNegEq]
  let Rq1 := array64 st.scratchPtr aBuf ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) trBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  let Rr1 := array64 st.scratchPtr aBuf ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  refine wp_divmod_pack_ret (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
    (s5 := tqBuf) (s6 := trBuf) (s7 := s7) (qXs := tqBuf) (rXs := trBuf) (Rq := Rq1) (Rr := Rr1)
    hPack hwf hbNe0 hqBit hnaLim hnbLim hfree
    haLen hbLen hqLen hrLen (htqLen.trans hs5) (htrLen.trans hs6) hs7
    (by rw [htqLen]; exact htqTn)
    (Nat.lt_of_le_of_lt (Nat.le_trans htqTn (by rw [hs5]; exact Nat.succ_le_succ hnaLim))
      (d_true rfl))
    (by rw [htrLen]; exact htrTn)
    (lt_pow64_of_le_limit (Nat.le_trans htrTn (Nat.le_of_eq hs6)) hnbLim)
    (by rw [htqVal, hqSignEq]; have h1 := hediv
        rw [ite_eq_left_of_eq_true (a := za.natAbs / zb.natAbs + 1)
          (b := za.natAbs / zb.natAbs) (eq_true hcond)] at h1; exact h1.symm)
    (by rw [htrVal]; have h1 := hemod
        rw [ite_eq_left_of_eq_true (a := zb.natAbs - za.natAbs % zb.natAbs)
          (b := za.natAbs % zb.natAbs) (eq_true hcond)] at h1; exact h1.symm)
    (fun _ hm' => by dsimp only [Rq1]; unfold scratch7 at hm'; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rq1] at hm'; unfold scratch7; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rq1] at hm'; dsimp only [Rr1]; fperm hm')
    (fun _ _ _ hm' => by dsimp only [Rr1] at hm'; unfold scratch7; fperm hm')
    (by unfold scratch7; fperm hm6) hOk

private theorem bi_divmod_general_work_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b remOut oldRem naBv nbBv pB pQ pR pTq pTr : Val i64}
    {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hscr : 3 * biLimbs za + 3 * biLimbs zb + 1 ≤ st.scratch.length)
    (hnaBv : naBv = BitVec.ofNat 64 (biLimbs za))
    (hnbBv : nbBv = BitVec.ofNat 64 (biLimbs zb))
    (hpBEq : pB = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8)
    (hpQEq : pQ = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8)
    (hpREq : pR = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8)
    (hpTqEq : pTq = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8)
    (hpTrEq : pTr = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 + 1 * 8)
    (hm : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr st.scratch ⋆
      optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (bi_divmod_general_work_sub pool a b remOut
      naBv nbBv st.scratchPtr pB pQ pR pTq pTr) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
  have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  have hnaToNat : naBv.toNat = na := by rw [hnaBv]; exact ofNat_toNat_lim (Nat.le_refl na) hnaLim
  have hnbToNat : nbBv.toNat = nb := by rw [hnbBv]; exact ofNat_toNat_lim (Nat.le_refl nb) hnbLim
  have hscr6 : na + nb + na + nb + (na + 1) + nb = 3 * na + 3 * nb + 1 := by
    rw [scr7_off1, scr7_off2, scr7_off3, scr7_off4]
  have hle5 : 3 * na + 2 * nb + 1 + nb ≤ st.scratch.length := by rw [scr7_off4]; exact hscr
  have hle4 : 2 * na + 2 * nb + (na + 1) ≤ st.scratch.length :=
    Nat.le_trans (scr7_off3 na nb ▸ Nat.le_add_right _ nb) hle5
  have hle3 : 2 * na + nb + nb ≤ st.scratch.length :=
    Nat.le_trans (scr7_off2 na nb ▸ Nat.le_add_right _ (na + 1)) hle4
  have hle2 : na + nb + na ≤ st.scratch.length :=
    Nat.le_trans (scr7_off1 na nb ▸ Nat.le_add_right _ nb) hle3
  have hle1 : na + nb ≤ st.scratch.length := Nat.le_trans (Nat.le_add_right _ na) hle2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hsp7⟩ :
      ∃ s1 s2 s3 s4 s5 s6 s7,
        s1.length = na ∧ s2.length = nb ∧ s3.length = na ∧ s4.length = nb ∧
        s5.length = na + 1 ∧ s6.length = nb ∧
        3 * na + 3 * nb + 1 + s7.length = st.scratch.length ∧
        array64 st.scratchPtr st.scratch =
          scratch7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 := by
    refine ⟨st.scratch.take na, (st.scratch.drop na).take nb,
      (st.scratch.drop (na + nb)).take na, (st.scratch.drop (2 * na + nb)).take nb,
      (st.scratch.drop (2 * na + 2 * nb)).take (na + 1),
      (st.scratch.drop (3 * na + 2 * nb + 1)).take nb,
      st.scratch.drop (3 * na + 3 * nb + 1),
      List.length_take_of_le (Nat.le_trans (Nat.le_add_right na nb) hle1),
      take_len_of_add_le hle1, take_len_of_add_le hle2, take_len_of_add_le hle3,
      take_len_of_add_le hle4, take_len_of_add_le hle5, add_drop_len hscr, ?_⟩
    have h := array64_split7 st.scratchPtr st.scratch na nb na nb (na + 1) nb (hscr6 ▸ hscr)
    rw [scr7_off1, scr7_off2, scr7_off3, scr7_off4] at h; exact h
  have hlimA := lt_pow58_of_le_limit hnaLim
  have hlimB := lt_pow58_of_le_limit hnbLim
  have hlimAB : na + nb < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.add_le_add hnaLim hnbLim) (d_true rfl)
  have hlim2AB : 2 * na + nb < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 2 hnaLim) hnbLim) (d_true rfl)
  have hlim2A2B : 2 * na + 2 * nb < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 2 hnaLim)
      (Nat.mul_le_mul_left 2 hnbLim)) (d_true rfl)
  have hlim3A2B : 2 * na + 2 * nb + na < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hnaLim)
      (Nat.mul_le_mul_left 2 hnbLim)) hnaLim) (d_true rfl)
  have hA8 : st.scratchPtr + BitVec.ofNat 64 na * (8 : BitVec 64) =
      st.scratchPtr + BitVec.ofNat 64 (8 * na) := bv64_ptr_mul8 st.scratchPtr hlimA
  have hpB' : pB = st.scratchPtr + BitVec.ofNat 64 (8 * na) := by rw [hpBEq]; exact hA8
  have hpQ' : pQ = st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) := by
    rw [hpQEq, ← hpBEq, hpB']; exact bv64_ptr_add_mul8 st.scratchPtr hlimA hlimB
  have hpR' : pR = st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) := by
    rw [hpREq, ← hpQEq, hpQ', bv64_ptr_add_mul8 st.scratchPtr hlimAB hlimA, scr7_off1]
  have hpTq' : pTq = st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) := by
    rw [hpTqEq, ← hpREq, hpR', bv64_ptr_add_mul8 st.scratchPtr hlim2AB hlimB, scr7_off2]
  have hpTr' : pTr = st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1)) := by
    rw [hpTrEq, ← hpTqEq, hpTq', show (1 : BitVec 64) * 8 = (8 : BitVec 64) from rfl,
      bv64_ptr_add_mul8 st.scratchPtr hlim2A2B hlimA]
    change st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb + na)) + 8 = _
    rw [bv64_ptr_add8 st.scratchPtr _ hlim3A2B, Nat.add_assoc, scr7_off3]
  let poolMeta :=
    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length)
  let scrTail :=
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  dsimp only [bi_divmod_general_work_sub]
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, s1,
    poolMeta ⋆ optCell64 remOut oldRem ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆ scrTail,
    hwf, hda, Nat.le_of_eq hs1.symm,
    by rw [hsp7] at hm; unfold scratch7 at hm; dsimp only [poolMeta, scrTail]; fperm hm, ?_⟩
  intro aBuf m2 haLen haVal _ hm2
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zb, s2,
    poolMeta ⋆ optCell64 remOut oldRem ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆ scrTail,
    hwf, hdb, Nat.le_of_eq hs2.symm, by rw [hpB']; fperm hm2, ?_⟩
  intro bBuf m3 hbLen hbVal hbTop hm3; dsimp only; clear hm hm2; rw [hpB'] at hm3
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨aBuf, bBuf, s3, s4,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ scrTail,
    by rw [hnaToNat]; exact hnaPos, by rw [hnbToNat]; exact hnbPos,
    by rw [hnaToNat]; exact Nat.le_of_eq (haLen.trans hs1).symm,
    by rw [hnbToNat]; exact Nat.le_of_eq (hbLen.trans hs2).symm,
    by rw [hnaToNat]; exact Nat.le_of_eq hs3.symm,
    by rw [hnbToNat]; exact Nat.le_of_eq hs4.symm,
    by rw [hnbToNat]; exact hbTop hnbPos,
    by rw [hpB', hpQ', hpR']; unfold BiPool.LimbsAt; dsimp only [poolMeta] at hm3
       fperm hm3, ?_⟩
  dsimp only; intro qBuf rBuf m4 hqBufLen hrBufLen hqBufVal hrBufVal hm4
  clear hm3; rw [hpB', hpQ', hpR'] at hm4
  rw [hnaToNat, hnbToNat, haVal, hbVal] at hqBufVal hrBufVal
  have hqBufL : qBuf.length = na := hqBufLen.trans hs3
  have hrBufL : rBuf.length = nb := hrBufLen.trans hs4
  refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
  refine ⟨qBuf,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆ scrTail,
    by rw [hnaToNat]; exact Nat.le_of_eq hqBufL.symm, by rw [hpQ']; fperm hm4, ?_⟩
  refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
  refine ⟨rBuf,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆ scrTail,
    by rw [hnbToNat]; exact Nat.le_of_eq hrBufL.symm, by rw [hpR']; fperm hm4, ?_⟩
  rw [hnaToNat, hnbToNat]
  let qLen := trimLenLoop qBuf na; let rLen := trimLenLoop rBuf nb
  have hqLenLe : qLen ≤ na := trimLenLoop_le qBuf na
  have hrLenLe : rLen ≤ nb := trimLenLoop_le rBuf nb
  have hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs := by
    rw [limbsVal_trimLenLoop qBuf na (Nat.le_of_eq hqBufL.symm)]; exact hqBufVal
  have hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs := by
    rw [limbsVal_trimLenLoop rBuf nb (Nat.le_of_eq hrBufL.symm)]; exact hrBufVal
  have hrLenToNat := ofNat_toNat_lim hrLenLe hnbLim
  have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
  have hbnegEq := bv64_hdr_sign_bit (z := zb) hnbMax
  have hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr na nb aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4 := by
    unfold scratch7; dsimp only [scrTail] at hm4; fperm hm4
  clear hm4
  refine wp_join_group (ts := [])
    (fun _ m' => m' = m4 ∧ ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0)) ?_ ?_
  · rintro _ _ _ ⟨rfl, hnot⟩
    dsimp only [Blocks.get_here, lift2, Arg.val]
    rw [hpQ', hpR', hanegEq, hbnegEq]
    exact bi_divmod_nonneg_pack_wp hPack hwf hbNe0 hqBit hqSignEq
      hnaLim hnbLim hfree (haLen.trans hs1) (hbLen.trans hs2) hqBufL hrBufL hs5 hs6 hs7
      hqLenLe hrLenLe hqLenVal hrLenVal hnot hm4Clean hOk
  · intro J hJ
    dsimp only [lift2, Arg.val]; rw [hanegEq]
    sym =>
      fsteps
      · ftactic =>
          have haNeg : za < 0 := by
            by_cases h : za < 0
            · exact h
            · have hne : (if za < 0 then (1#64 : BitVec 64) else 0#64) ≠ 0#64 := by assumption
              simp only [h, ↓reduceIte] at hne; exact absurd rfl hne
          have hrNe0 : za.natAbs % zb.natAbs ≠ 0 := fun h0 => hc (by
            rw [(trimLenLoop_eq_zero_iff rBuf nb (Nat.le_of_eq hrBufL.symm)).mpr
              (by rw [hrBufVal, h0])]; rfl)
          rw [hpB', hpQ', hpR', hpTq', hpTr', hnbBv, hbnegEq]; simp only [haNeg, ↓reduceIte]
          have hAdj := bi_divmod_neg_adjust_wp (X := X) hAdd1 hSub hPack hwf haNeg hbNe0
            hnaLim hnbLim hfree (haLen.trans hs1) (hbLen.trans hs2) hqBufL hrBufL hs5 hs6 hs7
            hbVal hqLenLe hrLenLe hqLenVal hrLenVal hrNe0 hm4Clean hOk
          dsimp only [bi_divmod_neg_adjust_sub] at hAdj; exact hAdj
      · ftactic =>
          refine ⟨rfl, fun ⟨_, h2⟩ => h2 ?_⟩
          have hrZero : rLen = 0 := by
            have := congrArg BitVec.toNat hc; rwa [hrLenToNat] at this
          rw [← hrLenVal, hrZero]; rfl
      · ftactic =>
          refine ⟨rfl, fun ⟨h1, _⟩ => ?_⟩
          simp only [h1, ↓reduceIte] at hc; exact absurd hc (d_true rfl)

/-- Private helper for the general multi-limb path of `bi_divmod`. -/
private theorem bi_divmod_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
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
    wp Γ Q X (bi_divmod_general_sub pool a b remOut) m := by
  dsimp only [bi_divmod_general_sub]
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, optCell64 remOut oldRem ⋆ R, hwf, hda, by fperm hm, ?_⟩
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zb, optCell64 remOut oldRem ⋆ R, hwf, hdb, by fperm hm, ?_⟩
  sym =>
    fsteps
    · ftactic =>
        exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (lt_max_of_le_limit
          (Nat.le_refl _) hnaLim))
          (Nat.lt_of_lt_of_le hc (Nat.mod_le _ _)))
    · ftactic =>
        exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (lt_max_of_le_limit
          (Nat.le_refl _) hnbLim))
          (Nat.lt_of_lt_of_le hc (Nat.mod_le _ _)))
    · ftactic =>
        have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
             optCell64 remOut oldRem ⋆ R)) m := by
          unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
        generalize hRdv : (cell64 pool st.limbsPtr ⋆
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
          optCell64 remOut oldRem ⋆ R) = Rdv at hmBox
        clear hRdv
        sym =>
          fsteps
          ftactic =>
            clear hmBox Rdv; unfold BiPool.At BiPool.LimbsAt at hm
            exact bi_divmod_general_work_wp hUnpack hDiv hTrim hAdd1 hSub hPack hwf
              hda hdb haNe0 hbNe0 hnaLim hnbLim hfree hscr rfl rfl rfl rfl rfl rfl rfl
              (by fperm hm) hOk

private theorem bi_divmod_inline_wp {Γ : Env}
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    {pool remOut aNeg bNeg amag bmag oldRem : Val i64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hia : isInlineInt za)
    (hfree : 4 ≤ st.limbs.length - st.len)
    (haneg : aNeg = if za < 0 then 1#64 else 0#64)
    (hbneg : bNeg = if zb < 0 then 1#64 else 0#64)
    (hamagEq : amag.toNat = za.natAbs) (hbmagEq : bmag.toNat = zb.natAbs)
    (hqBit : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64 ∨
      ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 1#64)
    (hqSignEq : ∀ m : Nat, (if ((if za < 0 then 1#64 else 0#64) ^^^
        (if zb < 0 then 1#64 else 0#64)) = 0#64 then (m : Int) else -(m : Int)) =
      if ¬(za < 0) = (zb < 0) then -(m : Int) else (m : Int))
    (hediv : za.ediv zb = if ¬(za < 0) = (zb < 0) then
      -((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs : Nat) : Int)
      else ((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs : Nat) : Int))
    (hemod : za.emod zb =
      ((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then zb.natAbs - za.natAbs % zb.natAbs else za.natAbs % zb.natAbs : Nat) : Int))
    (hm : (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then 2 else 4) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (bi_divmod_inline_sub pool remOut aNeg bNeg bmag
      (amag / bmag) (amag % bmag)) m := by
  dsimp only [bi_divmod_inline_sub]
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hq0Nat : (amag / bmag).toNat = za.natAbs / zb.natAbs := by
    rw [BitVec.toNat_udiv, hamagEq, hbmagEq]
  have hr0Nat : (amag % bmag).toNat = za.natAbs % zb.natAbs := by
    rw [BitVec.toNat_umod, hamagEq, hbmagEq]
  have hqnEq : aNeg ^^^ bNeg =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
    rw [haneg, hbneg]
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
        refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val, lift2]; unfold BiPool.At at hm
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
          hwf, by change (aNeg ^^^ bNeg) = 0#64 ∨ (aNeg ^^^ bNeg) = 1#64; rw [hqnEq]; exact hqBit,
          Nat.le_trans (d_true (p := 2 ≤ 4) rfl) hfree, by fperm hm, ?_⟩
        dsimp only; intro qh st1 m4 hwf1' hExt1 hlen1 hscr1 hqNe hqDen hm4
        have hqZ : (if (aNeg ^^^ bNeg) = 0#64 then (qMag.toNat : Int) else -(qMag.toNat : Int)) =
            za.ediv zb := by
          rw [hqnEq, hqSignEq, hqMagEq]; exact hediv.symm
        have hqDen' : BigInt.Denotes st1 qh (za.ediv zb) := by
          change BigInt.Denotes st1 qh
            (if (aNeg ^^^ bNeg) = 0#64 then (qMag.toNat : Int) else -(qMag.toNat : Int)) at hqDen
          rwa [hqZ] at hqDen
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m' => Q (qh, ()) m') (fun _ _ _ h => h) ?_
            intro J hJ
            sym =>
              fsteps
              · ftactic =>
                  have hremNe : remOut ≠ 0#64 := hc
                  refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val]
                  refine ⟨st1, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
                    hwf1', Or.inl rfl,
                    by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]
                       exact free_after_step hwf.1 hlen1 hfree,
                    by fperm hm4, ?_⟩
                  dsimp only; intro rh st2 m5 hwf2' hExt2 hlen2 hscr2 hrNe hrDen hm5
                  simp only [hrValEq, ← hemod] at hrDen
                  unfold optCell64 at hm5; simp only [hremNe, ↓reduceIte] at hm5
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i m6 hm6
                      have hExt12 := PoolState.Extends.trans hExt1 hExt2
                      refine hOk qh rh st2 m6 hwf2' hExt12
                        (by simp only [hremNe, ↓reduceIte]
                            exact Nat.le_trans hlen2
                              (Nat.add_assoc st.len 2 2 ▸ Nat.add_le_add_right hlen1 2))
                        hqNe (BigInt.Denotes.mono hExt2 hqDen') (fun _ => ⟨hrNe, hrDen⟩) ?_
                      unfold BiPool.At optCell64; simp only [hremNe, ↓reduceIte]
                      rw [hExt12.2.1, hscr2, hscr1]; fperm hm6
              · ftactic =>
                  have hrem0 : remOut = 0#64 := hc
                  refine hOk qh oldRem st1 m4 hwf1' hExt1
                    (by simp only [hrem0, ↓reduceIte]; exact hlen1)
                    hqNe hqDen' (fun h => absurd hrem0 h) ?_
                  unfold BiPool.At; rw [hExt1.2.1, hscr1]; fperm hm4
      · intro J hJ
        sym =>
          fsteps
          · ftactic =>
              have hanegT : za < 0 := by
                by_cases h : za < 0
                · exact h
                · have hne : ¬ aNeg = 0#64 := by assumption
                  rw [haneg] at hne; simp only [h, ↓reduceIte] at hne
                  exact False.elim (hne trivial)
              have hr0Ne : za.natAbs % zb.natAbs ≠ 0 := fun h0 => hc (by
                apply BitVec.eq_of_toNat_eq; rw [hr0Nat, h0]; rfl)
              have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨hanegT, hr0Ne⟩
              have hq1 : (amag / bmag + 1#64).toNat = za.natAbs / zb.natAbs + 1 := by
                rw [BitVec.toNat_add, hq0Nat, show (1#64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ
                    (Nat.le_trans (Nat.div_le_self _ _) (natAbs_le_pow62 hia))) (d_true rfl))]
              have hr1 : (bmag - amag % bmag).toNat = zb.natAbs - za.natAbs % zb.natAbs := by
                have hlt : (amag % bmag).toNat < bmag.toNat := by
                  rw [hr0Nat, hbmagEq]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt)), hbmagEq, hr0Nat]
              exact ⟨rfl, by simp only [hcond]; exact hq1, by simp only [hcond]; exact hr1⟩
          · ftactic =>
              have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := fun ⟨_, h2⟩ => by
                have := congrArg BitVec.toNat hc; rw [hr0Nat] at this; exact h2 this
              exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩
          · ftactic =>
              have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := fun ⟨h1, _⟩ => by
                have heq : aNeg = 0#64 := by assumption
                rw [haneg] at heq; simp only [h1, ↓reduceIte] at heq
                exact absurd heq (d_true rfl)
              exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩

/-! ## 15. `bi_divmod_wp` -/

public section

theorem bi_divmod_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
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
        have hbNe0 : zb ≠ 0 :=
          fun h => (by assumption : b ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdb).mpr h)
        have ha0 := (BigInt.Denotes.eq_one_iff hda).mp hc
        have hden0 : BigInt.Denotes st 1#64 (za.ediv zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 / zb); rw [Int.zero_ediv]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        have hrem0 : BigInt.Denotes st 1#64 (za.emod zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 % zb); rw [Int.zero_emod]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        refine wp_join_group (ts := []) (fun _ m' =>
            ∃ rh, (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st rh (za.emod zb)) ∧
              (BiPool.At pool st ⋆ optCell64 remOut rh ⋆ R) m') ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨rh, hrh, hm1⟩; dsimp only [Blocks.get_here]; sym =>
            fsteps; ftactic =>
              exact hOk hbNe0 1#64 rh st m1 hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)
                (d_true rfl) hden0 hrh hm1
        · intro J hJ; sym =>
            fsteps
            · ftactic =>
                have hne : remOut ≠ 0#64 := hc
                unfold optCell64 at hm; simp only [hne, ↓reduceIte] at hm; sym =>
                  fsteps; ftactic =>
                    rename_i m1 hm1
                    refine ⟨1#64, fun _ => ⟨d_true rfl, hrem0⟩, ?_⟩
                    unfold optCell64; simp only [hne, ↓reduceIte]; fperm hm1
            · ftactic => exact ⟨oldRem, fun h => absurd hc h, hm⟩
    · ftactic =>
        have hbNe0 : zb ≠ 0 :=
          fun h => (by assumption : b ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdb).mpr h)
        have haNe0 : za ≠ 0 :=
          fun h => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hda).mpr h)
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hc
        have hna1 : biLimbs za = 1 := by rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : biLimbs zb = 1 := by rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
        have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1, hamagEq⟩; subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts :=
                [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2, hbmagEq⟩; subst m2; dsimp only [Blocks.get_here]
                have hbmagNe0 : bmag ≠ 0#64 := fun h0 => by
                  have :=
                    congrArg BitVec.toNat h0; rw [hbmagEq] at this;
                    exact hbNe0 (Int.natAbs_eq_zero.mp this)
                refine wp_udiv_of hbmagNe0 (wp_urem_of hbmagNe0 ?_)
                exact bi_divmod_inline_wp hMag1 hwf hbNe0 hia
                  (by dsimp only [na, nb] at hfree'; rwa [hna1, hnb1] at hfree')
                  haneg hbneg hamagEq hbmagEq hqBit hqSignEq hediv hemod hm
                  (fun qh rh st' m' hwf' hExt hlen' =>
                    hOk hbNe0 qh rh st' m' hwf' hExt (by rwa [hna1, hnb1]))
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have hbNe0 : zb ≠ 0 :=
          fun h => (by assumption : b ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdb).mpr h)
        have haNe0 : za ≠ 0 :=
          fun h => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hda).mpr h)
        exact bi_divmod_general_wp hLen hUnpack hDiv hTrim hAdd1 hSub hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm (hOk hbNe0)

end

private theorem bi_gcd_loop_step_wp {Γ : Env}
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pool nu nv : BitVec 64} {st : PoolState} {za zb : Int} {maxn n : Nat}
    {uBuf vBuf qBuf rBuf s5 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64]}
    (hmaxLim : maxn ≤ biOpLimbLimit)
    (huL : uBuf.length = maxn) (hvL : vBuf.length = maxn)
    (hqL : qBuf.length = maxn) (hrL : rBuf.length = maxn)
    (hnuPos : 0 < nu.toNat) (hnuLe : nu.toNat ≤ maxn)
    (hnvPos : 0 < nv.toNat) (hnvLe : nv.toNat ≤ maxn)
    (hvTop : vBuf[nv.toNat - 1]! ≠ 0#64)
    (hvEqN : limbsVal (vBuf.take nv.toNat) = n)
    (hgcd : Nat.gcd (limbsVal (uBuf.take nu.toNat))
      (limbsVal (vBuf.take nv.toNat)) = Nat.gcd za.natAbs zb.natAbs)
    (hml : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    (hBack : ∀ n' uv' m', n' < n →
      (∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
        uBuf.length = maxn ∧ vBuf.length = maxn ∧
        qBuf.length = maxn ∧ rBuf.length = maxn ∧
        0 < uv'.1.toNat ∧ uv'.1.toNat ≤ maxn ∧ uv'.2.1.toNat ≤ maxn ∧
        (0 < uv'.2.1.toNat → vBuf[uv'.2.1.toNat - 1]! ≠ 0#64) ∧
        limbsVal (vBuf.take uv'.2.1.toNat) = n' ∧
        Nat.gcd (limbsVal (uBuf.take uv'.1.toNat))
          (limbsVal (vBuf.take uv'.2.1.toNat)) = Nat.gcd za.natAbs zb.natAbs ∧
        (BiPool.LimbsAt pool st ⋆
          scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) m') →
      J uv' m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var st.scratchPtr, Arg.var nu,
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)), Arg.var nv,
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))),
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), Arg.var nv, PUnit.unit)
        fun p_18 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var st.scratchPtr, Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)),
         Arg.var nv, PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)),
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), Arg.var p_18.fst, PUnit.unit)
        fun _ => Expr.jump J (Arg.var nv, Arg.var p_18.fst, PUnit.unit)) ml := by
  have hvPos := LeanQbe.T.LimbGrind.limbsVal_pos_of_top hnvPos (le_of_le_eq hnvLe hvL) hvTop
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨uBuf, vBuf, qBuf, rBuf, BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    hnuPos, hnvPos, le_of_le_eq hnuLe huL, le_of_le_eq hnvLe hvL,
    le_of_le_eq hnuLe hqL, le_of_le_eq hnvLe hrL, hvTop, by unfold scratch5 at hml; fperm hml, ?_⟩
  dsimp only; intro qBuf' rBuf' m4 hqL' hrL' _ hrVal hm4; clear hml
  refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
  refine ⟨rBuf', BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    le_of_le_eq hnvLe (hrL'.trans hrL), by fperm hm4, ?_⟩
  obtain ⟨nr, hnrDef⟩ : ∃ k, k = trimLenLoop rBuf' nv.toNat := ⟨_, rfl⟩; rw [← hnrDef]
  have hnrLe : nr ≤ nv.toNat := hnrDef ▸ trimLenLoop_le rBuf' nv.toNat
  have hnrMax := Nat.le_trans hnrLe hnvLe
  have hnrToNat := ofNat_toNat_lim hnrMax hmaxLim
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine ⟨uBuf, vBuf, BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    le_of_le_eq hnvLe huL, le_of_le_eq hnvLe hvL, by fperm hm4, ?_⟩
  intro m5 hm5; clear hm4
  obtain ⟨uBuf', hu'Def⟩ : ∃ l, l = vBuf.take nv.toNat ++ uBuf.drop nv.toNat := ⟨_, rfl⟩
  rw [← hu'Def] at hm5
  have hu'L : uBuf'.length = maxn := by rw [hu'Def]; exact splice_len hvL huL hnvLe
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine ⟨vBuf, rBuf', BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    by rw [hnrToNat]; exact Nat.le_trans hnrLe (le_of_le_eq hnvLe hvL),
    by rw [hnrToNat]; exact Nat.le_trans hnrLe (le_of_le_eq hnvLe (hrL'.trans hrL)),
    by fperm hm5, ?_⟩
  intro m6 hm6; clear hm5; rw [hnrToNat] at hm6
  obtain ⟨vBuf', hv'Def⟩ : ∃ l, l = rBuf'.take nr ++ vBuf.drop nr := ⟨_, rfl⟩
  rw [← hv'Def] at hm6
  have hv'L : vBuf'.length = maxn := by rw [hv'Def]; exact splice_len (hrL'.trans hrL) hvL hnrMax
  have hu'Tk : uBuf'.take nv.toNat = vBuf.take nv.toNat :=
    by rw [hu'Def]; exact splice_take (le_of_le_eq hnvLe hvL)
  have hv'Tk : vBuf'.take nr = rBuf'.take nr := by
    rw [hv'Def]; exact splice_take (Nat.le_trans hnrLe (le_of_le_eq hnvLe (hrL'.trans hrL)))
  have hv'Val : limbsVal (vBuf'.take nr) = limbsVal (uBuf.take nu.toNat) % limbsVal
    (vBuf.take nv.toNat) := by
    rw [hv'Tk, hnrDef, limbsVal_trimLenLoop rBuf' nv.toNat (le_of_le_eq hnvLe (hrL'.trans hrL)),
      hrVal]
  have hltN : limbsVal (vBuf'.take nr) < n := by rw [hv'Val, ← hvEqN]; exact Nat.mod_lt _ hvPos
  have hv'Top : 0 < nr → vBuf'[nr - 1]! ≠ 0#64 := fun hpos => by
    rw [hv'Def, splice_getElem_last (hrL'.trans hrL) hvL hpos hnrMax, hnrDef]
    exact trimLenLoop_nonzero rBuf' nv.toNat (hnrDef ▸ hpos)
  dsimp only [wp]
  refine hBack (limbsVal (vBuf'.take nr)) (nv, BitVec.ofNat 64 nr, ()) m6 hltN
    ⟨uBuf', vBuf', qBuf', rBuf', hu'L, hv'L, hqL'.trans hqL, hrL'.trans hrL,
     hnvPos, hnvLe, by rw [hnrToNat]; exact hnrMax, by rw [hnrToNat]; exact hv'Top,
       by rw [hnrToNat],
     by rw [hnrToNat, hu'Tk, hv'Val, nat_gcd_step, hgcd], by unfold scratch5; fperm hm6⟩

private theorem bi_gcd_loop_exit_wp {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool nu nv : BitVec 64} {st : PoolState} {za zb : Int} {maxn : Nat}
    {uBuf vBuf qBuf rBuf s5 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hmaxLim : maxn ≤ biOpLimbLimit)
    (hmaxEq : maxn = max (biLimbs za) (biLimbs zb))
    (hfree : maxn + 1 ≤ st.limbs.length - st.len)
    (huL : uBuf.length = maxn) (hvL : vBuf.length = maxn)
    (hqL : qBuf.length = maxn) (hrL : rBuf.length = maxn)
    (hs5 : 4 * maxn + s5.length = st.scratch.length)
    (hnuLe : nu.toNat ≤ maxn)
    (hnv0 : nv.toNat = 0)
    (hgcd : Nat.gcd (limbsVal (uBuf.take nu.toNat))
      (limbsVal (vBuf.take nv.toNat)) = Nat.gcd za.natAbs zb.natAbs)
    (hml : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (Arg.var pool, Arg.imm 0, Arg.var st.scratchPtr, Arg.var nu, PUnit.unit) fun pr =>
        Expr.ret (Arg.var pr.fst, PUnit.unit)) ml := by
  have hwf3 := hwf.2.2
  have huVal : limbsVal (uBuf.take nu.toNat) = Nat.gcd za.natAbs zb.natAbs := by
    rw [← hgcd, hnv0, List.take_zero, limbsVal, Nat.gcd_zero_right]
  have hgcdLimbs : biLimbs (Nat.gcd za.natAbs zb.natAbs : Int) ≤ maxn :=
    hmaxEq ▸ biLimbs_gcd_le za zb
  have hgcdMax := lt_max_of_le_limit hgcdLimbs hmaxLim
  have h00 : ((0 : BitVec 64) = 0#64) = True := eq_true rfl
  refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, uBuf,
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    hwf, Or.inl rfl, le_of_le_eq hnuLe huL,
    by simp only [huVal, h00, ↓reduceIte]; exact hgcdMax,
    by simp only [huVal, h00, ↓reduceIte]
       exact Nat.le_trans (Nat.succ_le_succ hgcdLimbs) hfree,
    by unfold scratch5 at hml; fperm hml, ?_⟩
  dsimp only; intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
  simp only [huVal, h00, ↓reduceIte] at hlen' hden'
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = uBuf ++ vBuf ++ qBuf ++ rBuf ++ s5 := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, huL, hvL, hqL, hrL]
    rw [← Nat.two_mul, ← Nat.succ_mul 2, ← Nat.succ_mul 3]; exact hs5
  have ⟨hwf'', hExt'', hExt'⟩ := repack_scratch_ok hwf3 hwf' hExt hscrEq hscr'Len
  refine hQ res { st' with scratch := scr' } m' hwf'' hExt''
    (by dsimp only; exact Nat.le_trans hlen' (Nat.succ_le_succ (Nat.add_le_add_left hgcdLimbs _)))
    hne' (BigInt.Denotes.mono hExt' hden') ?_
  have hjn := array64_join5 st.scratchPtr uBuf vBuf qBuf rBuf s5
    maxn maxn maxn maxn huL hvL hqL hrL
  rw [← Nat.two_mul, ← Nat.succ_mul 2, ← Nat.succ_mul 3, ← hscr'Def] at hjn
  have hm'' : (BiPool.LimbsAt pool st' ⋆ array64 st'.scratchPtr scr' ⋆ R) m' := by
    rw [hExt.2.1, ← hjn]; fperm hm'
  have hL : BiPool.LimbsAt pool { st' with scratch := scr' } = BiPool.LimbsAt pool st' := by
    unfold BiPool.LimbsAt; dsimp only; rw [hscr'Len, ← hExt.2.2.2.1]
  unfold BiPool.At; rwa [hL]

/-- Private helper for the multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_loop_wp {Γ : Env}
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb : Int} {maxn : Nat}
    {u0Buf v0Buf s3 s4 s5 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (haNe0 : za ≠ 0) (_hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hmaxEq : maxn = max (biLimbs za) (biLimbs zb))
    (hfree : maxn + 1 ≤ st.freeLimbs)
    (hu0L : u0Buf.length = maxn) (hv0L : v0Buf.length = maxn)
    (hs3 : s3.length = maxn) (hs4 : s4.length = maxn)
    (hs5 : 4 * maxn + s5.length = st.scratch.length)
    (hu0Val : limbsVal (u0Buf.take (biLimbs za)) = za.natAbs)
    (hv0Val : limbsVal (v0Buf.take (biLimbs zb)) = zb.natAbs)
    (hv0Top : 0 < biLimbs zb → v0Buf[biLimbs zb - 1]! ≠ 0#64)
    (hm3 : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn u0Buf v0Buf s3 s4 s5 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    let pV := st.scratchPtr + BitVec.ofNat 64 (8 * maxn)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))
    wp Γ Q X (bi_gcd_loop_sub pool st.scratchPtr pV pQ pR
      (BitVec.ofNat 64 na) (BitVec.ofNat 64 nb)) m3 := by
  dsimp only [bi_gcd_loop_sub]
  let na := biLimbs za; let nb := biLimbs zb
  have hmaxLim : maxn ≤ biOpLimbLimit := hmaxEq ▸ Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnaToNat := ofNat_toNat_lim (Nat.le_refl na) hnaLim
  have hnbToNat := ofNat_toNat_lim (Nat.le_refl nb) hnbLim
  refine wp_loop_group (fun n uv ml =>
    ∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
      uBuf.length = maxn ∧ vBuf.length = maxn ∧
      qBuf.length = maxn ∧ rBuf.length = maxn ∧
      0 < uv.1.toNat ∧ uv.1.toNat ≤ maxn ∧ uv.2.1.toNat ≤ maxn ∧
      (0 < uv.2.1.toNat → vBuf[uv.2.1.toNat - 1]! ≠ 0#64) ∧
      limbsVal (vBuf.take uv.2.1.toNat) = n ∧
      Nat.gcd (limbsVal (uBuf.take uv.1.toNat))
        (limbsVal (vBuf.take uv.2.1.toNat)) = Nat.gcd za.natAbs zb.natAbs ∧
      (BiPool.LimbsAt pool st ⋆ scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    ?_ ?_
  · rintro J n ⟨nu, nv, ⟨⟩⟩ ml hBack
      ⟨uBuf, vBuf, qBuf, rBuf, huL, hvL, hqL, hrL, hnuPos, hnuLe, hnvLe,
       hvTop, hvEqN, hgcd, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hnuPos hnuLe hnvLe hvTop hvEqN hgcd
    sym =>
      fsteps
      · ftactic =>
          have hnvPos : 0 < nv.toNat := hc
          exact bi_gcd_loop_step_wp hDiv hTrim hCopy hmaxLim huL hvL hqL hrL
            hnuPos hnuLe hnvPos hnvLe (hvTop hnvPos) hvEqN hgcd hml hBack
      · ftactic =>
          have hnv0' : nv.toNat = 0 := Nat.eq_zero_of_not_pos hc
          exact bi_gcd_loop_exit_wp hPack hwf hmaxLim hmaxEq hfree' huL hvL hqL hrL hs5
            hnuLe hnv0' hgcd hml hQ
  · intro J hJ; dsimp only [wp]
    refine hJ (limbsVal (v0Buf.take nb)) (BitVec.ofNat 64 na, BitVec.ofNat 64 nb, ()) m3
      ⟨u0Buf, v0Buf, s3, s4, hu0L, hv0L, hs3, hs4,
       by rw [hnaToNat]; exact hnaPos,
       by rw [hnaToNat, hmaxEq]; exact Nat.le_max_left _ _,
       by rw [hnbToNat, hmaxEq]; exact Nat.le_max_right _ _,
       by rw [hnbToNat]; exact hv0Top, by rw [hnbToNat],
       by rw [hnaToNat, hnbToNat, hu0Val, hv0Val], hm3⟩

/-- Private helper for the general multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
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
    wp Γ Q X (bi_gcd_general_sub pool a b) m := by
  dsimp only [bi_gcd_general_sub]
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hmaxLim : maxn ≤ biOpLimbLimit := Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hm, ?_⟩
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
  refine wp_join_group (ts := [i64])
    (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
  · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
    subst m1; subst hmv; dsimp only [Blocks.get_here]
    have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
      unfold BiPool.At BiPool.LimbsAt at hm; fperm hm
    generalize hRgcd : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Rgcd at hmBox
    clear hRgcd
    sym =>
      fsteps
      · ftactic =>
          exact False.elim (Nat.not_lt_of_ge
            (Nat.le_of_lt (lt_max_of_le_limit (Nat.le_refl _) hmaxLim))
            (Nat.lt_of_lt_of_le hc (Nat.mod_le _ _)))
      · ftactic =>
          clear hmBox Rgcd; unfold BiPool.At BiPool.LimbsAt at hm
          have h4m : maxn + maxn + maxn + maxn = 4 * maxn := by
            rw [← Nat.two_mul, ← Nat.succ_mul 2, ← Nat.succ_mul 3]
          have h3m : 3 * maxn + maxn ≤ st.scratch.length := by rw [← Nat.succ_mul 3]; exact hscr
          have h2m : 2 * maxn + maxn ≤ st.scratch.length :=
            Nat.le_trans (Nat.succ_mul 2 maxn ▸ Nat.le_add_right _ maxn) h3m
          have h1m : maxn + maxn ≤ st.scratch.length :=
            Nat.le_trans (Nat.two_mul maxn ▸ Nat.le_add_right _ maxn) h2m
          obtain ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hs4, hs5, hsp5⟩ :
              ∃ s1 s2 s3 s4 s5, s1.length = maxn ∧ s2.length = maxn ∧
                s3.length = maxn ∧ s4.length = maxn ∧
                4 * maxn + s5.length = st.scratch.length ∧
                array64 st.scratchPtr st.scratch =
                  scratch5 st.scratchPtr maxn s1 s2 s3 s4 s5 := by
            refine ⟨st.scratch.take maxn, (st.scratch.drop maxn).take maxn,
              (st.scratch.drop (2 * maxn)).take maxn, (st.scratch.drop (3 * maxn)).take maxn,
              st.scratch.drop (4 * maxn),
              List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h1m),
              take_len_of_add_le h1m, take_len_of_add_le h2m, take_len_of_add_le h3m,
              add_drop_len hscr, ?_⟩
            have h := array64_split5 st.scratchPtr st.scratch maxn maxn maxn maxn (h4m ▸ hscr)
            rw [← Nat.two_mul, ← Nat.succ_mul 2, ← Nat.succ_mul 3] at h; exact h
          have hlimM := lt_pow58_of_le_limit hmaxLim
          have hlim2M : 2 * maxn < 2 ^ 58 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmaxLim) (d_true rfl)
          have hpV : st.scratchPtr + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * maxn) := bv64_ptr_mul8 st.scratchPtr hlimM
          have hpQ : st.scratchPtr + BitVec.ofNat 64 (8 * maxn) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr hlimM hlimM, ← Nat.two_mul]
          have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr hlim2M hlimM, ← Nat.succ_mul 2]
          refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
          refine ⟨st, za, s1,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hda, hs1 ▸ Nat.le_max_left na nb,
            by rw [hsp5] at hm; unfold scratch5 at hm; fperm hm, ?_⟩
          intro u0Buf m2 hu0Len hu0Val _ hm2
          refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
          refine ⟨st, zb, s2,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 st.scratchPtr u0Buf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hdb, hs2 ▸ Nat.le_max_right na nb, by rw [hpV]; fperm hm2, ?_⟩
          intro v0Buf m3 hv0Len hv0Val hv0Top hm3
          dsimp only; clear hm hm2; rw [hpV] at hm3
          have hnu0 := bv64_hdr_limbs (z := za) hnaMax
          have hnv0 := bv64_hdr_limbs (z := zb) hnbMax
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hpV, hpQ, hpR, hnu0, hnv0]
              exact bi_gcd_loop_wp hDiv hTrim hCopy hPack hwf haNe0 hbNe0 hnaLim hnbLim rfl hfree
                (hu0Len.trans hs1) (hv0Len.trans hs2) hs3 hs4 hs5 hu0Val hv0Val hv0Top
                (by unfold BiPool.LimbsAt scratch5; fperm hm3) hQ
  · intro J hJ
    sym =>
      fsteps
      · ftactic =>
          rw [Nat.mod_eq_of_lt (lt_pow64_of_le_limit (Nat.le_refl _) hnbLim),
            Nat.mod_eq_of_lt (lt_pow64_of_le_limit (Nat.le_refl _) hnaLim)] at hc
          exact ⟨rfl, congrArg (BitVec.ofNat 64) (Nat.max_eq_left (Nat.le_of_lt hc)).symm⟩
      · ftactic =>
          rw [Nat.mod_eq_of_lt (lt_pow64_of_le_limit (Nat.le_refl _) hnbLim),
            Nat.mod_eq_of_lt (lt_pow64_of_le_limit (Nat.le_refl _) hnaLim)] at hc
          exact ⟨rfl, congrArg (BitVec.ofNat 64) (Nat.max_eq_right (Nat.not_lt.mp hc)).symm⟩

/-! ## 16. `bi_gcd_wp` -/

public section

theorem bi_gcd_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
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
        have ha0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hb0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) (d_true rfl)
          (by rw [ha0, hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]
              exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩) hm
    · ftactic =>
        have ha0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hnbLe := Nat.le_max_right na nb
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ; refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩; sym =>
          fsteps
          · ftactic =>
              have hlt : zb < 0 := by
                by_cases h : zb < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -zb := by
                rw [ha0, Int.natAbs_zero, Nat.gcd_zero_left]; exact int_natAbs_neg hlt
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st, zb, R, hwf, hdb, Nat.le_trans (Nat.succ_le_succ hnbLe) hfree', hm,
                fun res st' m' hwf' hExt hlen' hne' hden' hm' => ?_⟩
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) :=
                by rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt
                (Nat.le_trans hlen' (Nat.succ_le_succ
                  (Nat.add_le_add_left hnbLe st.len))) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ zb < 0 :=
                fun h => by simp only [h, ↓reduceIte] at hc; exact absurd hc (d_true rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = zb := by
                rw [ha0, Int.natAbs_zero, Nat.gcd_zero_left]; exact int_natAbs_nn hnn
              have hden'' : BigInt.Denotes st b (Nat.gcd za.natAbs zb.natAbs : Int) := by rwa [hgEq]
              exact hQ b st m hwf (PoolState.Extends.refl st)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
                  (BigInt.Denotes.ne_zero hdb) hden'' hm
    · ftactic =>
        have hb0 := (BigInt.Denotes.eq_one_iff hdb).mp hc; have hnaLe := Nat.le_max_left na nb
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ; refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩; sym =>
          fsteps
          · ftactic =>
              have hlt : za < 0 := by
                by_cases h : za < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -za := by
                rw [hb0, Int.natAbs_zero, Nat.gcd_zero_right]; exact int_natAbs_neg hlt
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st, za, R, hwf, hda, Nat.le_trans (Nat.succ_le_succ hnaLe) hfree', hm,
                fun res st' m' hwf' hExt hlen' hne' hden' hm' => ?_⟩
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) :=
                by rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt
                (Nat.le_trans hlen' (Nat.succ_le_succ
                  (Nat.add_le_add_left hnaLe st.len))) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ za < 0 :=
                fun h => by simp only [h, ↓reduceIte] at hc; exact absurd hc (d_true rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = za := by
                rw [hb0, Int.natAbs_zero, Nat.gcd_zero_right]; exact int_natAbs_nn hnn
              have hden'' : BigInt.Denotes st a (Nat.gcd za.natAbs zb.natAbs : Int) := by rwa [hgEq]
              exact hQ a st m hwf (PoolState.Extends.refl st)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
                  (BigInt.Denotes.ne_zero hda) hden'' hm
    · ftactic =>
        have haNe0 : za ≠ 0 :=
          fun h => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hda).mpr h)
        have hbNe0 : zb ≠ 0 :=
          fun h => (by assumption : b ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdb).mpr h)
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hc
        have hna1 : na = 1 :=
          by change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 :=
          by change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        have hmax1 : maxn = 1 := by dsimp only [maxn]; rw [hna1, hnb1]; rfl
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia; have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨u0, ⟨⟩⟩ m1 ⟨hm1, hu0⟩; subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts :=
                [i64]) (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨v0, ⟨⟩⟩ m2 ⟨hm2, hv0⟩; subst m2; dsimp only [Blocks.get_here]
                refine wp_loop_inv (fun uv m' => m' = m ∧ Nat.gcd uv.1.toNat uv.2.1.toNat =
                    Nat.gcd za.natAbs zb.natAbs) (fun uv _ => uv.2.1.toNat)
                  (fun J hJ => hJ (u0, v0, ()) m ⟨rfl, by rw [hu0, hv0]⟩) ?_
                rintro J ⟨u, v, ⟨⟩⟩ m3 ⟨hm3, hgcd⟩ hBack
                subst m3; dsimp only [Blocks.get_here]; dsimp only at hgcd
                sym =>
                  fstep; fstep
                  · tactic =>
                      have hvPos := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
                      exact wp_urem_of hc (hBack (v, u % v, ()) m
                        (by dsimp only; rw [BitVec.toNat_umod]; exact Nat.mod_lt u.toNat hvPos)
                        ⟨rfl, by dsimp only; rw [BitVec.toNat_umod, nat_gcd_step, hgcd]⟩)
                  · tactic =>
                      have huEq : u.toNat = Nat.gcd za.natAbs zb.natAbs := by
                        rw [← hgcd, hc, show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_right]
                      refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
                        by unfold PoolState.freeLimbs; rwa [hmax1] at hfree',
                          by fperm [BiPool.At] hm,
                        fun res st' m' hwf' hExt hlen' hscr' hne' hden' hm' => ?_⟩
                      simp only [huEq] at hden'
                      refine hQ res st' m' hwf' hExt
                        (by
                          change st'.len ≤ st.len + maxn + 1
                          rw [hmax1, Nat.add_assoc]; exact hlen')
                        hne' hden' ?_
                      unfold BiPool.At; rw [hExt.2.1, hscr']; fperm hm'
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 : za ≠ 0 :=
          fun h => (by assumption : a ≠ 1#64) ((BigInt.Denotes.eq_one_iff hda).mpr h)
        have hbNe0 : zb ≠ 0 :=
          fun h => (by assumption : b ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdb).mpr h)
        exact bi_gcd_general_wp hLen hUnpack hDiv hTrim hCopy hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm hQ

end

end LeanQbe.T.Std.BigNum.Proofs
