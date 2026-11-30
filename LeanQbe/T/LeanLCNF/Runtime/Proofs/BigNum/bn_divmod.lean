/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bn_divmod` (`Runtime.Proofs.BigNum.bn_divmod`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bn_cmp_fixed_call_wp {Γ : Env} (hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec)
    {rs : List Ty} {a b n : Val i64} {aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (ha : n.toNat ≤ aXs.length) (hb : n.toNat ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    (hk : wp Γ Q X (k (cmpResult64 (limbsVal (aXs.take n.toNat))
        (limbsVal (bXs.take n.toNat)), ())) m) :
    wp Γ Q X (Expr.call "bn_cmp_fixed" (as := [i64, i64, i64]) (bs := [i64])
      (Arg.var a, Arg.var b, Arg.var n, ()) k) m := by
  apply wp_call_of_spec (as := [i64, i64, i64]) (bs := [i64])
  apply hCmpFixed
  exact ⟨aXs, bXs, R, ha, hb, hm, hk⟩

private theorem bv64_subb_step_eq (x y : BitVec 64) (bin bout : Bool)
    (hb : bout = true ↔ x.toNat < y.toNat + bin.toNat) :
    (x - y - BitVec.ofNat 64 bin.toNat).toNat + y.toNat + bin.toNat =
      x.toNat + bout.toNat * 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hbin1 : bin.toNat ≤ 1 := bool_toNat_le_one bin
  have hbin : (BitVec.ofNat 64 bin.toNat).toNat = bin.toNat := bv64_bool_toNat bin
  have hlin : (x - y - BitVec.ofNat 64 bin.toNat).toNat =
      (2 * 2 ^ 64 + x.toNat - y.toNat - bin.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hbin, Nat.add_mod_mod]; congr 1; omega
  rw [hlin]
  cases hb_lt : decide (x.toNat < y.toNat + bin.toNat)
  · have hle : y.toNat + bin.toNat ≤ x.toNat := by
      simp only [decide_eq_false_iff_not] at hb_lt; omega
    have hbf : bout = false := Bool.eq_false_iff.mpr fun h => by have := hb.mp h; omega
    rw [hbf, show 2 * 2 ^ 64 + x.toNat - y.toNat - bin.toNat =
        2 ^ 64 * 2 + (x.toNat - y.toNat - bin.toNat) by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  · have hlt : x.toNat < y.toNat + bin.toNat := of_decide_eq_true hb_lt
    have hbt : bout = true := hb.mpr hlt
    rw [hbt, show 2 * 2 ^ 64 + x.toNat - y.toNat - bin.toNat =
        2 ^ 64 + (2 ^ 64 + x.toNat - y.toNat - bin.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp; omega

private theorem limbsVal_dvd_pow_of_low_zero (xs : List (BitVec 64)) (k n : Nat)
    (hk : k ≤ n) (hn : n ≤ xs.length) (hz : ∀ j (hj : j < k), xs[j]'(by omega) = 0#64) :
    2 ^ (64 * k) ∣ limbsVal (xs.take n) := by
  have hsplit : xs.take n = xs.take k ++ (xs.drop k).take (n - k) := by
    simpa [show k + (n - k) = n by omega] using List.take_add (l := xs) (i := k) (j := n - k)
  have hzero : limbsVal (xs.take k) = 0 := by
    refine limbsVal_zero_iff.mpr fun x hx => ?_
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [List.length_take_of_le (by omega)] at hj
    rw [List.getElem_take]; exact hz j hj
  rw [hsplit, limbsVal_append, List.length_take_of_le (by omega), hzero, Nat.zero_add]
  exact Nat.dvd_mul_right _ _

private theorem nat_or_pow2_eq_add_of_pow_succ_dvd {m b : Nat} (hdvd : 2 ^ (b + 1) ∣ m) :
    m ||| (1 <<< b) = m + 2 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; obtain ⟨q, rfl⟩ := hdvd
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have hbit0 : ∀ k n, (2 ^ (k + 1) * n).testBit k = false := fun k n => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    simp
  rcases Nat.lt_trichotomy i b with hib | rfl | hib
  · obtain ⟨k, hk⟩ : ∃ k, b = i + 1 + k := ⟨b - (i + 1), by omega⟩
    rw [hk, show i + 1 + k + 1 = (i + 1) + (k + 1) by omega, Nat.pow_add 2 (i + 1) (k + 1),
      Nat.pow_add 2 (i + 1) k, Nat.mul_assoc, ← Nat.mul_add, hbit0, hbit0, hbit0]; rfl
  · have ht : (2 ^ i).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_self (Nat.two_pow_pos _)]; simp
    rw [hbit0 i q, ht, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mul_assoc,
      ← Nat.mul_add_one, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    simp
  · rw [nat_testBit_false_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two hib), Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ i = 2 ^ (b + 1) * 2 ^ (i - (b + 1)) by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self b)),
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    simp

private theorem divmod_q_set_props {qHi : Nat} {qw : BitVec 64} {w' kNat : Nat}
    (hkPos : 0 < kNat) (hkLe : kNat ≤ 64)
    (hqHi : 2 ^ (64 * (w' + 1)) ∣ qHi) (hqw : 2 ^ kNat ∣ qw.toNat) :
    let k' := kNat - 1
    let pos' := 64 * w' + k'
    let qVal := qHi + 2 ^ (64 * w') * qw.toNat
    let qwNext := qw ||| (1#64 <<< k')
    2 ^ k' ∣ qwNext.toNat ∧
    qHi + 2 ^ (64 * w') * qwNext.toNat = qVal ||| (1 <<< pos') ∧
    (qVal ||| (1 <<< pos')) >>> pos' = 2 * (qVal >>> (pos' + 1)) + 1 ∧
    qVal >>> pos' = 2 * (qVal >>> (pos' + 1)) := by
  intro k' pos' qVal qwNext
  have hkEq : kNat = k' + 1 := by omega
  have hkLt64 : k' < 64 := by omega
  have h1shl : (1#64 <<< k').toNat = 2 ^ k' := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two hkLt64)]
  have hqwDvd : 2 ^ (k' + 1) ∣ qw.toNat := hkEq ▸ hqw
  have hqwOr : qw.toNat ||| (1#64 <<< k').toNat = qw.toNat + 2 ^ k' := by
    conv => lhs; rw [h1shl, ← Nat.one_mul (2 ^ k'), ← Nat.shiftLeft_eq]
    exact nat_or_pow2_eq_add_of_pow_succ_dvd hqwDvd
  have hqwDvdNext : 2 ^ k' ∣ qwNext.toNat := by
    dsimp [qwNext]
    rw [hqwOr]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hqwDvd) (Nat.dvd_refl _)
  have hposDvd : 2 ^ (pos' + 1) ∣ qVal := by
    dsimp [qVal, pos']
    have h1 : 2 ^ (64 * w' + k' + 1) ∣ 2 ^ (64 * (w' + 1)) :=
      Nat.pow_dvd_pow 2 (by omega)
    refine Nat.dvd_add (Nat.dvd_trans (by simpa [Nat.add_assoc] using h1) hqHi) ?_
    rw [show 64 * w' + k' + 1 = 64 * w' + (k' + 1) by omega, Nat.pow_add]
    exact Nat.mul_dvd_mul_left _ hqwDvd
  have hqValOr : qVal ||| (1 <<< pos') = qVal + 2 ^ pos' :=
    nat_or_pow2_eq_add_of_pow_succ_dvd hposDvd
  have hqNextEq : qHi + 2 ^ (64 * w') * qwNext.toNat = qVal ||| (1 <<< pos') := by
    dsimp [qwNext, qVal, pos']
    rw [hqwOr, hqValOr, Nat.mul_add, Nat.add_assoc, ← Nat.pow_add]
  obtain ⟨qh, hqh⟩ := hposDvd
  have hdivSucc : qVal >>> (pos' + 1) = qh := by
    rw [Nat.shiftRight_eq_div_pow, hqh, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hdivPos : qVal >>> pos' = 2 * qh := by
    rw [Nat.shiftRight_eq_div_pow, hqh,
        show 2 ^ (pos' + 1) = 2 ^ pos' * 2 by rw [Nat.pow_succ],
        Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hdivAdd : (qVal ||| (1 <<< pos')) >>> pos' = 2 * qh + 1 := by
    rw [hqValOr, Nat.shiftRight_eq_div_pow, hqh,
        show 2 ^ (pos' + 1) = 2 ^ pos' * 2 by rw [Nat.pow_succ],
        Nat.mul_assoc, ← Nat.mul_add_one,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  refine ⟨hqwDvdNext, hqNextEq, ?_, ?_⟩
  · rw [hdivSucc, hdivAdd]
  · rw [hdivSucc, hdivPos]

private theorem divmod_post_sub_eq {rVal bVal inBit rShiftedVal cbit rSubVal nb : Nat} {br : Bool}
    (hr : rVal < bVal) (_hb : bVal < 2 ^ (64 * nb)) (hin : inBit ≤ 1)
    (hrShLt : rShiftedVal < 2 ^ (64 * nb)) (hcbit : cbit ≤ 1)
    (hsh : rShiftedVal + 2 ^ (64 * nb) * cbit = 2 * rVal + inBit)
    (hge : bVal ≤ 2 * rVal + inBit)
    (hrSubLt : rSubVal < 2 ^ (64 * nb))
    (hsub : rSubVal + bVal = rShiftedVal + (if br then 2 ^ (64 * nb) else 0)) :
    rSubVal = 2 * rVal + inBit - bVal := by
  by_cases hc0 : cbit = 0
  · rw [hc0, Nat.mul_zero, Nat.add_zero] at hsh
    rw [hsh] at hsub
    exact (sub_borrow_false_of_le hrSubLt hge hsub).2
  · have hc1 : cbit = 1 := by omega
    rw [hc1, Nat.mul_one] at hsh
    have hbr : br = true := by
      by_cases hbF : br = true
      · exact hbF
      · simp only [hbF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsub
        omega
    simp only [hbr, ↓reduceIte] at hsub
    omega

private theorem cmpResult64_sge0_iff (x y : Nat) :
    ((0#64).sle (cmpResult64 x y) = true ↔ y ≤ x) ∧
    (0 ≤ (cmpResult64 x y).toInt ↔ y ≤ x) := by
  dsimp [cmpResult64]
  by_cases hlt : x < y
  · simp only [hlt, ↓reduceIte]
    refine ⟨⟨fun h => absurd h Bool.false_ne_true, fun h => by omega⟩,
            ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · by_cases hgt : x > y
    · simp only [hlt, ↓reduceIte, hgt]
      refine ⟨⟨fun _ => by omega, fun _ => rfl⟩,
              ⟨fun _ => by omega, fun _ => by decide⟩⟩
    · simp only [hlt, ↓reduceIte, hgt]
      refine ⟨⟨fun _ => by omega, fun _ => rfl⟩,
              ⟨fun _ => by omega, fun _ => by decide⟩⟩

private theorem divmod_inBit_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> simp

private theorem bn_divmod_fast1_post {a na b nb q r : BitVec 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hna1 : na.toNat = 1) (hnb1 : nb.toNat = 1) (ha0 : 0 < aXs.length)
    (hb0 : 0 < bXs.length) (hq0 : 0 < qXs.length) (hr0 : 0 < rXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆
      array64 q (qXs.set 0 (aXs[0] / bXs[0])) ⋆
      array64 r (rXs.set 0 (aXs[0] % bXs[0])) ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    Q () m := by
  let q1 := qXs.set 0 (aXs[0] / bXs[0])
  let r1 := rXs.set 0 (aXs[0] % bXs[0])
  have hTake1 : ∀ {xs : List (BitVec 64)} (h : 0 < xs.length),
      limbsVal (xs.take 1) = xs[0].toNat := fun {xs} h => by
    simp [list_take_succ_append h]
  have hq1Val : limbsVal (q1.take na.toNat) =
      limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) := by
    dsimp [q1]
    rw [hna1, hnb1, hTake1 (by rw [List.length_set]; exact hq0), hTake1 ha0, hTake1 hb0,
      List.getElem_set_self, BitVec.toNat_udiv]
  have hr1Val : limbsVal (r1.take nb.toNat) =
      limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) := by
    dsimp [r1]
    rw [hna1, hnb1, hTake1 (by rw [List.length_set]; exact hr0), hTake1 ha0, hTake1 hb0,
      List.getElem_set_self, BitVec.toNat_umod]
  exact hQ q1 r1 m (by rw [List.length_set]) (by rw [List.length_set]) hq1Val hr1Val hm

private def divmodShiftExpr (nb r inBitBv : BitVec 64)
    (exitExpr : Tup Val [i64, i64] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js => Blocks.cons
      (fun p_16 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                    args := (Arg.var p_16.snd.fst, Arg.var nb, ()) } fun p_17 =>
        Expr.jnz (Arg.var p_17.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_16.snd.fst, Arg.imm 8, ()) } fun p_18 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var r, Arg.var p_18.fst, ()) } fun p_19 =>
           Expr.load i64 (Arg.var p_19.fst) fun ld =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_16.snd.fst, Arg.imm 8, ()) } fun p_20 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var r, Arg.var p_20.fst, ()) } fun p =>
           Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
             fun p_21 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                       args := (Arg.var ld, Arg.var p_21.fst, ()) } fun p_22 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                       args := (Arg.var p_22.fst, Arg.var p_16.fst, ()) } fun p_23 =>
           Expr.store (Arg.var p_23.fst) (Arg.var p.fst)
             (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 63, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                          args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_16.snd.fst, Arg.imm 1, ()) } fun p_24 =>
              Expr.jump Js.fst (Arg.var p.fst, Arg.var p_24.fst, ())))
          (exitExpr p_16))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var inBitBv, Arg.imm 0, ())

private def divmodGeExpr (b nb r cbit : BitVec 64)
    (geBody : Tup Val [Ty.bool] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[Ty.bool]])
    (fun _Js => Blocks.cons geBody Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                args := (Arg.var cbit, Arg.imm 0, ()) } fun p_18 =>
    Expr.jnz (Arg.var p_18.fst) (Expr.jump Js.fst (Arg.imm true, ()))
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_cmp_fixed"
        (Arg.var r, Arg.var b, Arg.var nb, ()) fun p =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) }
         fun p_19 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 Ty.bool,
                   args := (Arg.var p.fst, Arg.var p_19.fst, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
         (Expr.jump Js.fst (Arg.imm false, ())))

private def divmodSubExpr (b nb r : BitVec 64)
    (exitExpr : Tup Val [Ty.bool, i64] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[Ty.bool, i64]])
    (fun Js_2 => Blocks.cons
      (fun p_19 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                    args := (Arg.var p_19.snd.fst, Arg.var nb, ()) } fun p_20 =>
        Expr.jnz (Arg.var p_20.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_19.snd.fst, Arg.imm 8, ()) } fun p_21 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var r, Arg.var p_21.fst, ()) } fun p_22 =>
           Expr.load i64 (Arg.var p_22.fst) fun ld =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_19.snd.fst, Arg.imm 8, ()) } fun p_23 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b, Arg.var p_23.fst, ()) } fun p_24 =>
           Expr.load i64 (Arg.var p_24.fst) fun ld_1 =>
           Expr.let_ { sig := [i64, i64, Ty.bool], code := OpCode.subb 64,
                       args := (Arg.var ld, Arg.var ld_1, Arg.var p_19.fst, ()) } fun p_25 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_19.snd.fst, Arg.imm 8, ()) } fun p_26 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var r, Arg.var p_26.fst, ()) } fun p =>
           Expr.store (Arg.var p_25.fst) (Arg.var p.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_19.snd.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js_2.fst (Arg.var p_25.snd.fst, Arg.var p.fst, ())))
          (exitExpr p_19))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm false, Arg.imm 0, ())

private def divmodWordLoopExpr (a na b nb q r : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p_6 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool,
                      args := (Arg.var p_6.fst, Arg.imm 0, ()) } fun p_7 =>
          Expr.jnz (Arg.var p_7.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var p_6.fst, Arg.imm 1, ()) } fun p_8 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p_8.fst, Arg.imm 8, ()) } fun p_9 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var a, Arg.var p_9.fst, ()) } fun p_10 =>
             Expr.load i64 (Arg.var p_10.fst) fun ld =>
             Expr.group (sig := [[i64, i64]])
               (fun Js_1 =>
                 Blocks.cons
                   (fun p_11 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool,
                                 args := (Arg.var p_11.snd.fst, Arg.imm 0, ()) } fun p_12 =>
                     Expr.jnz (Arg.var p_12.fst)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                    args := (Arg.var p_11.snd.fst, Arg.imm 1, ()) } fun p_13 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                                    args := (Arg.var ld, Arg.var p_13.fst, ()) } fun p_14 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                    args := (Arg.var p_14.fst, Arg.imm 1, ()) } fun p_15 =>
                        divmodShiftExpr nb r p_15.fst fun p_16 =>
                          divmodGeExpr b nb r p_16.fst fun p_18 =>
                            Expr.group (sig := [[i64]])
                              (fun Js_k =>
                                Blocks.cons
                                  (fun p => Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_13.fst,
                                    ()))
                                  Blocks.nil)
                              fun Js_k =>
                              Expr.jnz (Arg.var p_18.fst)
                                (divmodSubExpr b nb r fun _ =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                              args := (Arg.imm 1, Arg.var p_13.fst, ()) } fun p =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                              args := (Arg.var p_11.fst, Arg.var p.fst, ()) }
                                    fun p =>
                                  Expr.jump Js_k.fst (Arg.var p.fst, ()))
                                (Expr.jump Js_k.fst (Arg.var p_11.fst, ())))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_8.fst, Arg.imm 8, ()) } fun p_13 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var q, Arg.var p_13.fst, ()) } fun p =>
                        Expr.store (Arg.var p_11.fst) (Arg.var p.fst)
                          (Expr.jump Js.fst (Arg.var p_8.fst, ()))))
                   Blocks.nil)
               fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, Arg.imm 64, ()))
            (Expr.ret ()))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var na, ())

private theorem bn_divmod_shift_loop_wp {Γ : Env}
    {Q : Post []} {X : XPost} {a b q r nb inBitBv : BitVec 64}
    {aXs bXs qXs' rXs rXs'' : List (BitVec 64)} {R : Mem 64 → Prop} {mK : Mem 64}
    {exitExpr : Tup Val [i64, i64] → Expr Val Cont []}
    (_hnb : nb.toNat ≤ bXs.length) (hrLen' : rXs''.length = rXs.length)
    (hnr : nb.toNat ≤ rXs.length) (hrLenMax : rXs.length ≤ 2 ^ 61)
    (hinBitLt2 : inBitBv.toNat < 2)
    (hmK : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs'' ⋆ R) mK)
    (hk : ∀ cbit rCur mS,
      rCur.length = rXs.length → cbit.toNat < 2 →
      limbsVal (rCur.take nb.toNat) + 2 ^ (64 * nb.toNat) * cbit.toNat =
        2 * limbsVal (rXs''.take nb.toNat) + inBitBv.toNat →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rCur ⋆ R) mS →
      wp Γ Q X (exitExpr (cbit, nb, ())) mS) :
    wp Γ Q X (divmodShiftExpr nb r inBitBv exitExpr) mK := by
  dsimp only [divmodShiftExpr]
  refine wp_pair_up_loop 0 nb.toNat nb.isLt (t0 := i64) (α := List (BitVec 64))
    (fun jNat cbit rCur mS =>
      rCur.length = rXs.length ∧ cbit.toNat < 2 ∧
      (∀ i (_hi1 : jNat ≤ i) (_hi2 : i < nb.toNat)
        (hir : i < rCur.length) (hi2r : i < rXs''.length), rCur[i]'hir = rXs''[i]'hi2r) ∧
      limbsVal (rCur.take jNat) + 2 ^ (64 * jNat) * cbit.toNat =
        2 * limbsVal ((rXs''.take nb.toNat).take jNat) + inBitBv.toNat ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rCur ⋆ R) mS)
    (fun Js hJs => by
      sym =>
        fsteps
        tactic =>
          exact hJs inBitBv rXs'' mK (Nat.zero_le _)
            ⟨hrLen', hinBitLt2, fun _ _ _ _ _ => rfl, by simp, hmK⟩)
    ?_
  intro Js jNat cbit rCur mS hjLe hjLt64 hjToNat ⟨hrLenS, hcLt, hrRem, hShInv, hmS⟩ hRecS
  simp only [Blocks.get]
  sym =>
    fsteps
    · tactic =>
        have hjLtNb : jNat < nb.toNat := by c0_bv_omega
        have hj8 : (BitVec.ofNat 64 jNat * 8#64).toNat / 8 = jNat := by
          rw [bv64_mul8_toNat, hjToNat, Nat.mod_eq_of_lt (by omega),
            Nat.mul_div_right _ (by decide)]
        let rj := rXs''[jNat]'(by omega)
        have hrjEq : rCur[jNat]'(by omega) = rj :=
          hrRem jNat (le_refl _) hjLtNb (by omega) (by omega)
        let rjNext := (rj <<< 1) ||| cbit
        let cNext := rj >>> 63
        have hstep := shl_step_nat rj 1#64 cbit nat_lt_1_64 (by simpa using hcLt)
        rw [show (64#64 - 1#64 : BitVec 64) = 63#64 from rfl] at hstep
        have hcNextLt : cNext.toNat < 2 := by simpa [cNext] using hstep.2
        rename_i mPost pk hpk_eq hpkLen hmPost
        rw [hpk_eq] at hmPost
        simp only [hj8, hrjEq] at hmPost ⊢
        have hmS' : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆
            array64 r (rCur.set jNat rjNext) ⋆ R) mPost := by
          have hm2 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆
              array64 r (rCur.set jNat (cbit ||| rj <<< 1)) ⋆ R) mPost :=
            sep_cast hmPost (by ac_rfl)
          rwa [BitVec.or_comm cbit (rj <<< 1)] at hm2
        refine hRecS cNext (rCur.set jNat rjNext) mPost hjLtNb ⟨by simp [hrLenS], hcNextLt,
          fun i hi1 hi2 hir hi2r => by
            rw [List.getElem_set_ne (by omega)]; exact hrRem i (by omega) hi2 _ _,
          ?_, hmS'⟩
        rw [limbsVal_take_set_succ rCur rjNext (by omega)]
        have hrTakeNext := limbsVal_take_succ (xs := rXs''.take nb.toNat)
          (i := jNat) (by rw [List.length_take_of_le (by omega)]; exact hjLtNb)
        rw [List.getElem_take] at hrTakeNext; rw [hrTakeNext]
        have hstep1 : rjNext.toNat + 2 ^ 64 * cNext.toNat = rj.toNat * 2 + cbit.toNat := by
          simpa [rjNext, cNext] using hstep.1
        have hpow : 2 ^ (64 * jNat) * 2 ^ 64 = 2 ^ (64 * (jNat + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        have h1 : 2 ^ (64 * jNat) * (rjNext.toNat + 2 ^ 64 * cNext.toNat) =
            2 ^ (64 * jNat) * rjNext.toNat + 2 ^ (64 * (jNat + 1)) * cNext.toNat := by
          rw [Nat.mul_add, ← Nat.mul_assoc, hpow]
        have h2 : 2 ^ (64 * jNat) * (rj.toNat * 2 + cbit.toNat) =
            2 * (2 ^ (64 * jNat) * rj.toNat) + 2 ^ (64 * jNat) * cbit.toNat := by
          rw [Nat.mul_add, Nat.mul_comm rj.toNat 2, ← Nat.mul_assoc,
            Nat.mul_comm (2 ^ (64 * jNat)) 2, Nat.mul_assoc]
        have hz : 2 ^ (64 * jNat) * rjNext.toNat + 2 ^ (64 * (jNat + 1)) * cNext.toNat =
            2 * (2 ^ (64 * jNat) * rj.toNat) + 2 ^ (64 * jNat) * cbit.toNat := by
          rw [← h1, ← h2, hstep1]
        dsimp only [rj] at hz; rw [Nat.mul_add 2]; omega
    · tactic =>
        have hjEqNb : jNat = nb.toNat := by c0_bv_omega
        subst hjEqNb
        rw [List.take_take, Nat.min_self] at hShInv
        rw [bv64_ofNat_toNat]
        exact hk cbit rCur mS hrLenS hcLt hShInv hmS

private theorem bn_divmod_ge_check_wp {Γ : Env}
    (hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec)
    {Q : Post []} {X : XPost} {a b q r nb cbit : BitVec 64}
    {aXs bXs qXs' rCur : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {bVal rShVal rValOld inBit : Nat}
    {geBody : Tup Val [Ty.bool] → Expr Val Cont []}
    (hrCur : nb.toNat ≤ rCur.length) (hnb : nb.toNat ≤ bXs.length)
    (hbVal : bVal = limbsVal (bXs.take nb.toNat))
    (hrShVal : rShVal = limbsVal (rCur.take nb.toNat))
    (hcLt : cbit.toNat < 2)
    (hbLtPow : bVal < 2 ^ (64 * nb.toNat))
    (hrShEq : rShVal + 2 ^ (64 * nb.toNat) * cbit.toNat = 2 * rValOld + inBit)
    (hmS : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rCur ⋆ R) mS)
    (hgeBody : ∀ ge, ge = decide (bVal ≤ 2 * rValOld + inBit) →
      wp Γ Q X (geBody (ge, ())) mS) :
    wp Γ Q X (divmodGeExpr b nb r cbit geBody) mS := by
  let rPrime := 2 * rValOld + inBit
  dsimp only [divmodGeExpr]
  refine LeanQbe.T.wp_join_group
    (fun (ge, ()) mG => ge = decide (bVal ≤ rPrime) ∧ mG = mS)
    (fun _ ⟨geB, ⟨⟩⟩ mG ⟨hgeEq, hmG⟩ => by
      simp only [Blocks.get]
      subst hgeEq hmG
      exact hgeBody (decide (bVal ≤ rPrime)) rfl)
    ?_
  intro Jge hJge
  sym =>
    fsteps
    · tactic =>
        have hcbit1 : cbit.toNat = 1 := by
          by_cases hz : cbit.toNat = 0
          · have hc0 : cbit = 0#64 := BitVec.eq_of_toNat_eq hz
            exact absurd hc0 (by assumption)
          · omega
        have hgeTrue : bVal ≤ rPrime := by
          dsimp only [rPrime]; rw [← hrShEq, hcbit1, Nat.mul_one]; omega
        exact ⟨(decide_eq_true hgeTrue).symm, rfl⟩
    · tactic =>
        have hcbit0 : cbit.toNat = 0 := by c0_bv_omega
        rw [hcbit0, Nat.mul_zero, Nat.add_zero] at hrShEq
        have hrShEq' : rShVal = rPrime := hrShEq
        have hmCmp : (array64 r rCur ⋆ array64 b bXs ⋆
            (array64 a aXs ⋆ array64 q qXs' ⋆ R)) mS := sep_ac hmS
        refine bn_cmp_fixed_call_wp hCmpFixed hrCur hnb hmCmp ?_
        sym =>
          fsteps
          · tactic =>
              have hc : (0#64).sle (cmpResult64 (limbsVal (rCur.take nb.toNat))
                    (limbsVal (bXs.take nb.toNat))) = true := by assumption
              rw [← hbVal, ← hrShVal, (cmpResult64_sge0_iff _ _).1] at hc
              have hcmpTrue : bVal ≤ rPrime := by rwa [hrShEq'] at hc
              exact ⟨(decide_eq_true hcmpTrue).symm, rfl⟩
          · tactic =>
              have hcmpFalse : ¬ (bVal ≤ rPrime) := by
                rw [← hrShEq', ← (cmpResult64_sge0_iff rShVal bVal).1, hbVal, hrShVal]
                intro ht
                have hc : (0#64).sle (cmpResult64 (limbsVal (rCur.take nb.toNat))
                    (limbsVal (bXs.take nb.toNat))) = false := by assumption
                rw [hc] at ht; contradiction
              exact ⟨(decide_eq_false hcmpFalse).symm, rfl⟩

private theorem bn_divmod_sub_loop_wp {Γ : Env}
    {Q : Post []} {X : XPost} {a b q r nb : BitVec 64}
    {aXs bXs qXs' rCur rXs : List (BitVec 64)} {R : Mem 64 → Prop} {mG : Mem 64}
    {exitExpr : Tup Val [Ty.bool, i64] → Expr Val Cont []}
    (hnb : nb.toNat ≤ bXs.length) (hbLenMax : bXs.length ≤ 2 ^ 61)
    (hrLenS : rCur.length = rXs.length)
    (hnr : nb.toNat ≤ rXs.length) (_hrLenMax : rXs.length ≤ 2 ^ 61)
    (hmG : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rCur ⋆ R) mG)
    (hk : ∀ br rSub mSub,
      rSub.length = rXs.length →
      limbsVal (rSub.take nb.toNat) + limbsVal (bXs.take nb.toNat) =
        limbsVal (rCur.take nb.toNat) + (if br then 2 ^ (64 * nb.toNat) else 0) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rSub ⋆ R) mSub →
      wp Γ Q X (exitExpr (br, nb, ())) mSub) :
    wp Γ Q X (divmodSubExpr b nb r exitExpr) mG := by
  dsimp only [divmodSubExpr]
  refine wp_pair_up_loop 0 nb.toNat nb.isLt (t0 := Ty.bool) (α := List (BitVec 64))
    (fun jjNat br rSub mSub =>
      rSub.length = rXs.length ∧
      limbsVal (rSub.take jjNat) + limbsVal (bXs.take jjNat) =
        limbsVal (rCur.take jjNat) + (if br then 1 else 0) * 2 ^ (64 * jjNat) ∧
      (∀ i (_hi1 : jjNat ≤ i) (_hi2 : i < nb.toNat)
        (hir : i < rSub.length) (hic : i < rCur.length), rSub[i]'hir = rCur[i]'hic) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rSub ⋆ R) mSub)
    (fun Jsub hJsub => by
      sym =>
        fsteps
        tactic =>
          exact hJsub false rCur mG (Nat.zero_le _) ⟨hrLenS, by simp, fun _ _ _ _ _ => rfl, hmG⟩)
    ?_
  intro Jsub jjNat br rSub mSub hjjLe hjjLt64 hjjToNat ⟨hrLenSub, hSubInv, hrSubRem, hmSub⟩ hRecSub
  simp only [Blocks.get]
  sym =>
    fsteps
    · tactic =>
        have hjjLtNb : jjNat < nb.toNat := by c0_bv_omega
        have hjj8 : (BitVec.ofNat 64 jjNat * 8#64).toNat / 8 = jjNat := by
          rw [bv64_mul8_toNat, hjjToNat, Nat.mod_eq_of_lt (by omega),
            Nat.mul_div_right _ (by decide)]
        let rCurJ := rCur[jjNat]'(by omega)
        let bj := bXs[jjNat]'(by omega)
        have hrSubJ : rSub[jjNat]'(by omega) = rCurJ :=
          hrSubRem jjNat (le_refl _) hjjLtNb (by omega) (by omega)
        rename_i mPost pk hpk_eq hpkLen hmPost
        rw [hpk_eq] at hmPost
        simp only [hjj8, hrSubJ] at hmPost ⊢
        refine hRecSub _ (rSub.set jjNat (rCurJ - bj - BitVec.ofNat 64 br.toNat)) mPost hjjLtNb
          ⟨by simp [hrLenSub], ?_, fun i hi1 hi2 hir hic => by
            rw [List.getElem_set_ne (by omega)]; exact hrSubRem i (by omega) hi2 _ _,
            sep_cast hmPost (by ac_rfl)⟩
        rw [limbsVal_take_set_succ rSub _ (by omega),
          limbsVal_take_succ (Nat.lt_of_lt_of_le hjjLtNb hnb), limbsVal_take_succ (by omega)]
        exact subb_limbs_step hSubInv (bv64_subb_step_eq rCurJ bj br _ decide_eq_true_iff)
    · tactic =>
        have hjjEqNb : jjNat = nb.toNat := by c0_bv_omega
        subst hjjEqNb
        have hsubClean : limbsVal (rSub.take nb.toNat) + limbsVal (bXs.take nb.toNat) =
            limbsVal (rCur.take nb.toNat) + (if br then 2 ^ (64 * nb.toNat) else 0) := by
          rw [hSubInv]; cases br <;> simp
        rw [bv64_ofNat_toNat]
        exact hk br rSub mSub hrLenSub hsubClean hmSub

private theorem bn_divmod_word_loop_wp {Γ : Env}
    (hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec)
    {Q : Post []} {X : XPost} {a na b nb q r : BitVec 64}
    {aXs bXs qXs rXs qInit rInit : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {aVal bVal : Nat}
    (haVal : aVal = limbsVal (aXs.take na.toNat))
    (hbVal : bVal = limbsVal (bXs.take nb.toNat))
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (haLenMax : aXs.length ≤ 2 ^ 61) (hbLenMax : bXs.length ≤ 2 ^ 61)
    (_hqLenMax : qXs.length ≤ 2 ^ 61) (hrLenMax : rXs.length ≤ 2 ^ 61)
    (hbPos : 0 < bVal) (hbLtPow : bVal < 2 ^ (64 * nb.toNat)) (haLtPow : aVal < 2 ^ (64 * na.toNat))
    (hqInitLen : qInit.length = qXs.length) (hrInitLen : rInit.length = rXs.length)
    (hqInitZero : ∀ j (_hj : j < na.toNat) (hjq : j < qInit.length), qInit[j]'hjq = 0#64)
    (hqInitVal : limbsVal (qInit.take na.toNat) = 0)
    (hrInitZero : limbsVal (rInit.take nb.toNat) = 0)
    (hm0 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qInit ⋆ array64 r rInit ⋆ R) m0)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodWordLoopExpr a na b nb q r) m0 := by
  dsimp only [divmodWordLoopExpr]
  refine wp_cursor_down_loop na.toNat na.isLt (α := List (BitVec 64) × List (BitVec 64))
    (fun wNat ⟨qXs', rXs'⟩ mW =>
      qXs'.length = qXs.length ∧ rXs'.length = rXs.length ∧
      (∀ j (_hj : j < wNat) (hjq : j < qXs'.length), qXs'[j]'hjq = 0#64) ∧
      limbsVal (rXs'.take nb.toNat) < bVal ∧
      aVal >>> (64 * wNat) = (limbsVal (qXs'.take na.toNat) >>> (64 * wNat)) * bVal +
        limbsVal (rXs'.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) mW)
    (fun Jw hJw => by
      sym =>
        fsteps
        tactic =>
          rw [← bv64_ofNat_toNat na]
          refine hJw (qInit, rInit) m0 ⟨hqInitLen, hrInitLen, hqInitZero,
            by rw [hrInitZero]; exact hbPos, ?_, hm0⟩
          rw [hqInitVal, hrInitZero, Nat.zero_shiftRight, Nat.zero_mul, Nat.zero_add,
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt haLtPow])
    ?_
  intro Jw wNat ⟨qXs', rXs'⟩ mW hwLe hwLt64 hwToNat
    ⟨hqLen, hrLen, hqZero, hrLt, hOuterInv, hmW⟩ hRecW
  simp only [Blocks.get]
  sym =>
    fsteps_nogrp
    · tactic =>
        have hwPos : 0 < wNat := by c0_bv_omega
        let w' := wNat - 1; let aw := aXs[w']'(by omega)
        have hw1ToNat : (BitVec.ofNat 64 wNat - 1#64).toNat = w' := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hwToNat]; change 1 ≤ wNat; omega),
            hwToNat]; rfl
        have hw1_8 : ((BitVec.ofNat 64 wNat - 1#64) * 8#64).toNat / 8 = w' := by
          rw [bv64_mul8_toNat, hw1ToNat, Nat.mod_eq_of_lt (by omega),
            Nat.mul_div_right _ (by decide)]
        have hqZeroW' : qXs'[w']'(by omega) = 0#64 := hqZero w' (by omega) (by omega)
        have hqDvd : 2 ^ (64 * (w' + 1)) ∣ limbsVal (qXs'.take na.toNat) :=
          limbsVal_dvd_pow_of_low_zero qXs' (w' + 1) na.toNat (by omega) (by omega)
            fun j hj => hqZero j (by omega) (by omega)
        simp only [hw1_8]
        refine wp_pair_down_loop 64 nat_lt_64_pow64 (t0 := i64) (α := List (BitVec 64))
          (fun kNat qw rXs'' mK =>
            rXs''.length = rXs.length ∧ 2 ^ kNat ∣ qw.toNat ∧
            limbsVal (rXs''.take nb.toNat) < bVal ∧
            aVal >>> (64 * w' + kNat) =
              ((limbsVal (qXs'.take na.toNat) + 2 ^ (64 * w') * qw.toNat) >>> (64 * w' + kNat)) *
                bVal + limbsVal (rXs''.take nb.toNat) ∧
            (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs'' ⋆ R) mK)
          (fun Jk hJk => by
            sym =>
              fsteps
              tactic =>
                refine hJk 0#64 rXs' mW ⟨hrLen, Nat.dvd_zero _, hrLt, ?_, hmW⟩
                rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero,
                  show 64 * w' + 64 = 64 * wNat by omega]
                exact hOuterInv)
          ?_
        intro Jk kNat qw0 rXs'' mK hkLe hkLt64 hkToNat
          ⟨hrLen', hqwDvd, hrLtK, hInnerInv, hmK⟩ hRecK
        simp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · tactic =>
              have hkPos : 0 < kNat := by c0_bv_omega
              let k' := kNat - 1; let pos' := 64 * w' + k'; let inBitBv := (aw >>> k') &&& 1#64
              let inBit := if aVal.testBit pos' then 1 else 0
              have hk1ToNat : (BitVec.ofNat 64 kNat - (1 : BitVec 64)).toNat = k' := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hkToNat]; change 1 ≤ kNat; omega),
                  hkToNat]; rfl
              have hkMod64 : (BitVec.ofNat 64 kNat - (1 : BitVec 64)).toNat % 64 = k' := by
                rw [hk1ToNat]; exact Nat.mod_eq_of_lt (by omega)
              have hinBitEq : inBitBv.toNat = inBit := by
                have hawTest : aVal.testBit pos' = aw.toNat.testBit k' := by
                  rw [haVal]; dsimp [pos', aw]
                  have hdiv : (64 * w' + k') / 64 = w' := by omega
                  have hmod : (64 * w' + k') % 64 = k' := by omega
                  simp only [limbsVal_testBit, List.length_take_of_le hna, hdiv, hmod,
                    show w' < na.toNat by omega, ↓reduceDIte, List.getElem_take]
                dsimp [inBitBv, inBit]
                rw [hawTest, Nat.and_one_is_mod, BitVec.toNat_ushiftRight,
                  Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
                rcases Nat.mod_two_eq_zero_or_one (aw.toNat / 2 ^ k') with hmod | hmod <;>
                  simp [hmod]
              have hinBitLt2 : inBitBv.toNat < 2 := by
                rw [hinBitEq]; dsimp [inBit]; cases aVal.testBit pos' <;> simp
              dsimp only [Arg.val]
              simp only [hkMod64]
              refine bn_divmod_shift_loop_wp hnb hrLen' hnr hrLenMax hinBitLt2 hmK
                fun cbit rCur mS hrLenS hcLt hShInv hmS => ?_
              dsimp only
              let rShVal := limbsVal (rCur.take nb.toNat)
              let rValOld := limbsVal (rXs''.take nb.toNat); let rPrime := 2 * rValOld + inBit
              have hrShEq : rShVal + 2 ^ (64 * nb.toNat) * cbit.toNat = rPrime := by
                dsimp [rShVal, rValOld, rPrime]; rwa [← hinBitEq]
              have hrShLtPow : rShVal < 2 ^ (64 * nb.toNat) := by
                have h := limbsVal_lt_pow (rCur.take nb.toNat)
                rwa [List.length_take_of_le (by omega)] at h
              refine bn_divmod_ge_check_wp hCmpFixed (by omega) hnb hbVal rfl hcLt hbLtPow
                hrShEq hmS fun geB hgeEq => ?_
              subst hgeEq
              let qVal := limbsVal (qXs'.take na.toNat) + 2 ^ (64 * w') * qw0.toNat
              have hinvPos : aVal >>> (pos' + 1) = (qVal >>> (pos' + 1)) * bVal + rValOld := by
                simpa [qVal, rValOld, show 64 * w' + kNat = pos' + 1 by dsimp [pos', k']; omega]
                  using hInnerInv
              refine LeanQbe.T.wp_join_group
                (fun (ys : Tup Val [i64]) mN =>
                  ∃ (qwN : BitVec 64) (rXsN : List (BitVec 64)), rXsN.length = rXs.length ∧
                    ys.1 = qwN ∧ 2 ^ k' ∣ qwN.toNat ∧ limbsVal (rXsN.take nb.toNat) < bVal ∧
                    aVal >>> pos' = ((limbsVal (qXs'.take na.toNat) + 2 ^ (64 * w') * qwN.toNat)
                      >>> pos') * bVal + limbsVal (rXsN.take nb.toNat) ∧
                    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXsN ⋆ R) mN)
                (fun _ ⟨qwNBv, ⟨⟩⟩ mN ⟨qwN, rXsN, hrLenN, hqwN, hqwNDvd, hrNLt, hInvN, hmN⟩ => by
                  dsimp only [Blocks.get] at hqwN ⊢; subst qwNBv
                  sym =>
                    fsteps
                    tactic =>
                      exact hRecK k' qwN rXsN mN (by omega) ⟨hrLenN, hqwNDvd, hrNLt, hInvN, hmN⟩)
                ?_
              intro JkN hJkN
              have hqProps := divmod_q_set_props hkPos hkLe hqDvd hqwDvd; dsimp only at hqProps
              rcases hqProps with ⟨hqwNextDvd, hqNextOr, hqNextShr, hqShr⟩
              have hdm := divmod_bit_step hrLtK hinvPos; dsimp only at hdm
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hgeTrue : bVal ≤ rPrime := by dsimp [rPrime]; assumption
                    refine bn_divmod_sub_loop_wp hnb hbLenMax hrLenS hnr hrLenMax hmS
                      fun br rSub mSub hrLenSub hSubEq hmSub => ?_
                    have hrSubLtPow : limbsVal (rSub.take nb.toNat) < 2 ^ (64 * nb.toNat) := by
                      have h := limbsVal_lt_pow (rSub.take nb.toNat)
                      rwa [List.length_take_of_le (by omega)] at h
                    have hsubClean : limbsVal (rSub.take nb.toNat) + bVal =
                        rShVal + (if br then 2 ^ (64 * nb.toNat) else 0) := by
                      dsimp [rShVal]; rw [hbVal]; exact hSubEq
                    have hrSubEq : limbsVal (rSub.take nb.toNat) = rPrime - bVal :=
                      divmod_post_sub_eq hrLtK hbLtPow (divmod_inBit_le_one _)
                        hrShLtPow (by omega) hrShEq hgeTrue hrSubLtPow hsubClean
                    have hrSubLtB : limbsVal (rSub.take nb.toNat) < bVal := by
                      rw [hrSubEq]; dsimp [rPrime]
                      have : inBit ≤ 1 := divmod_inBit_le_one _
                      omega
                    have hdecT : decide (bVal ≤ 2 * rValOld + inBit) = true :=
                      decide_eq_true hgeTrue
                    dsimp only [rValOld, inBit] at hdecT
                    simp only [hdecT, ↓reduceIte] at hdm
                    have hqwNextEq : (qw0 ||| (1 : BitVec 64) <<<
                        ((BitVec.ofNat 64 kNat - 1).toNat % 64)) = qw0 ||| (1#64 <<< k') := by
                      rw [hkMod64]; rfl
                    sym =>
                      fsteps
                      tactic =>
                        rw [hqwNextEq]
                        refine ⟨qw0 ||| (1#64 <<< k'), rSub, hrLenSub, rfl, hqwNextDvd, hrSubLtB,
                          ?_, hmSub⟩
                        rw [hqNextOr, hrSubEq]; exact (hdm hqNextShr).1
                · tactic =>
                    have hgeFalse : ¬ (bVal ≤ rPrime) := by dsimp [rPrime]; assumption
                    have hdecF : decide (bVal ≤ 2 * rValOld + inBit) = false :=
                      decide_eq_false hgeFalse
                    dsimp only [rValOld, inBit] at hdecF
                    simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hdm
                    have hc0 : cbit.toNat = 0 := by
                      by_cases hz : cbit.toNat = 0
                      · exact hz
                      · have h1 : cbit.toNat = 1 := by omega
                        rw [h1, Nat.mul_one] at hrShEq; omega
                    have hrShEq' : limbsVal (rCur.take nb.toNat) = rPrime := by
                      dsimp [rShVal] at hrShEq
                      rw [hc0, Nat.mul_zero, Nat.add_zero] at hrShEq; exact hrShEq
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨qw0, rCur, hrLenS, rfl,
                          Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hqwDvd,
                          by rw [hrShEq']; dsimp [rPrime]; omega, ?_, hmS⟩
                        rw [hrShEq']; exact (hdm hqShr).1
          · tactic =>
              have hk0 : kNat = 0 := by c0_bv_omega
              subst hk0
              sym =>
                fsteps
                tactic =>
                  rename_i mPost pk hpk_eq hpkLen hmPost
                  rw [hpk_eq] at hmPost
                  simp only [hw1_8] at hmPost
                  refine hRecW w' (qXs'.set w' qw0, rXs'') mPost (by omega)
                    ⟨by simp [hqLen], hrLen', fun j hj _ => by
                      rw [List.getElem_set_ne (by omega)]; exact hqZero j (by omega) (by omega),
                      hrLtK, ?_, sep_ac hmPost⟩
                  have hqTakeSet : limbsVal ((qXs'.set w' qw0).take na.toNat) =
                      limbsVal (qXs'.take na.toNat) + 2 ^ (64 * w') * qw0.toNat := by
                    have h := limbsVal_take_set_of_lt qXs' qw0 (p := w') (M := na.toNat)
                      (by omega) (by omega)
                    rw [hqZeroW'] at h; simpa [Nat.mul_zero, Nat.add_zero] using h
                  rwa [← hqTakeSet, show 64 * w' + 0 = 64 * w' from Nat.add_zero _] at hInnerInv
    · tactic =>
        have hw0 : wNat = 0 := by c0_bv_omega
        subst hw0
        rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_zero] at hOuterInv
        have hqDiv : limbsVal (qXs'.take na.toNat) = aVal / bVal := by
          rw [hOuterInv, Nat.add_comm (limbsVal (qXs'.take na.toNat) * bVal),
            Nat.add_mul_div_right _ _ hbPos, Nat.div_eq_of_lt hrLt, Nat.zero_add]
        have hrMod : limbsVal (rXs'.take nb.toNat) = aVal % bVal := by
          rw [hOuterInv, Nat.add_comm (limbsVal (qXs'.take na.toNat) * bVal),
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
        rw [haVal, hbVal] at hqDiv hrMod
        exact hQ qXs' rXs' mW hqLen hrLen hqDiv hrMod hmW

/-- WP soundness proof for `bn_divmod` against `bnDivModSpec`. -/
public theorem bn_divmod_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec) (hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec) :
    ∀ xs m Q X, bnDivModSpec xs m Q X → Func.wp Γ bn_divmod_body xs m Q X := by
  intro ⟨a, na, b, nb, q, r, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, qXs, rXs, R, hnaPos, hnbPos, hna, hnb, hnq, hnr, hbLast, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc, sep_assoc] at hm
    exact array64_length_le_pow61 hm
  have hqLenMax : qXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_5 hm)
  have hrLenMax : rXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick4_5 hm)
  let aVal := limbsVal (aXs.take na.toNat); let bVal := limbsVal (bXs.take nb.toNat)
  have hbTakeNe : bXs.take nb.toNat ≠ [] := fun h => by
    have hlen := congrArg List.length h; simp [List.length_take_of_le hnb] at hlen; omega
  have hbTakeLast : (bXs.take nb.toNat).getLast hbTakeNe ≠ 0#64 := by
    rw [List.getLast_eq_getElem]
    have hlen : (bXs.take nb.toNat).length = nb.toNat := List.length_take_of_le hnb
    simp only [hlen, List.getElem_take]
    have h0 : bXs[nb.toNat - 1]! = bXs[nb.toNat - 1]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [← h0]; exact hbLast
  have hbPos : 0 < bVal := Nat.lt_of_lt_of_le (Nat.two_pow_pos _)
    (limbsVal_ge_pow_of_nonzero_last hbTakeNe hbTakeLast)
  have hbLtPow : bVal < 2 ^ (64 * nb.toNat) := by
    simpa [List.length_take_of_le hnb] using limbsVal_lt_pow (bXs.take nb.toNat)
  have haLtPow : aVal < 2 ^ (64 * na.toNat) := by
    simpa [List.length_take_of_le hna] using limbsVal_lt_pow (aXs.take na.toNat)
  unfold Func.wp bn_divmod_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine LeanQbe.T.wp_join_group
        (fun _ mJ => (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) mJ) ?_ ?_
      · intro Js ⟨⟩ mJ hmJ
        sym =>
          fsteps_nogrp
          tactic =>
            refine bn_zero_call_wp hZero hnq (sep_pick3_5 hmJ) fun q0 hmQ0 => ?_
            have hmQ0' := sep_unpick3_5 hmQ0
            let qInit := List.replicate na.toNat 0#64 ++ qXs.drop na.toNat
            have hqInitLen : qInit.length = qXs.length := by dsimp [qInit]; simp; omega
            have hqInitZero : ∀ j (_hj : j < na.toNat) (hjq : j < qInit.length),
                qInit[j]'hjq = 0#64 := fun j hj _ => by
              dsimp [qInit]; rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
            sym =>
              fsteps_nogrp
              tactic =>
                refine bn_zero_call_wp hZero hnr (sep_pick4_5 hmQ0') fun r0 hmR0 => ?_
                have hmR0' := sep_unpick4_5 hmR0
                let rInit := List.replicate nb.toNat 0#64 ++ rXs.drop nb.toNat
                have hrInitLen : rInit.length = rXs.length := by dsimp [rInit]; simp; omega
                have hrInitZero : limbsVal (rInit.take nb.toNat) = 0 := by
                  dsimp [rInit]; rw [List.take_append_of_le_length (by simp), List.take_replicate,
                    Nat.min_self, limbsVal_replicate_zero]
                have hqInitVal : limbsVal (qInit.take na.toNat) = 0 := by
                  dsimp [qInit]; rw [List.take_append_of_le_length (by simp), List.take_replicate,
                    Nat.min_self, limbsVal_replicate_zero]
                exact bn_divmod_word_loop_wp hCmpFixed rfl rfl hna hnb hnq hnr
                  haLenMax hbLenMax hqLenMax hrLenMax hbPos hbLtPow haLtPow hqInitLen
                  hrInitLen hqInitZero hqInitVal hrInitZero hmR0' hQ
      · intro Js hJs
        sym =>
          fsteps_nogrp
          · tactic =>
              have hnb1 : nb.toNat = 1 := by c0_bv_omega
              simp only [Nat.zero_div]
              have hb0 := hbLast
              rw [hnb1, Nat.sub_self, List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega)] at hb0
              exact hb0
          · tactic =>
              have hnb1 : nb.toNat = 1 := by c0_bv_omega
              simp only [Nat.zero_div]
              have hb0 := hbLast
              rw [hnb1, Nat.sub_self, List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega)] at hb0
              exact hb0
          · tactic =>
              have hna1 : na.toNat = 1 := by c0_bv_omega
              have hnb1 : nb.toNat = 1 := by c0_bv_omega
              rename_i mPost0 pk0 hpk0Eq hpk0Len hmPost0 mPost pk1 hpk1Eq hpk1Len hmPost1
              rw [hpk0Eq, hpk1Eq] at hmPost1
              simp only [Nat.zero_div] at hmPost1
              exact bn_divmod_fast1_post hna1 hnb1 (by omega) (by omega) (by omega)
                (by omega) (sep_ac hmPost1) hQ
          · tactic => exact hm
          · tactic => exact hm

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
