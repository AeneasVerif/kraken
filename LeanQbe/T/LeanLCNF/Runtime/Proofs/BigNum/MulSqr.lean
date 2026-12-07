/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Fused `bn_sqr_basecase` Non-Vacuous WP Proof (`MulSqr`)

Sub-AST extraction (`mulSqrExpr`) and non-vacuous WP soundness proof (`mulSqr_wp`) for the
`a == b && na == nb` squaring fast path of `bn_mul`:
- `na == 1`: single `umul128(a[0], a[0])`
- `na ≥ 2`: off-diagonal upper triangle (`mul_1_u4` + dual-carry `addmul_1_u4`) followed by
  the fused double-and-add-diagonal pass (`(w << 1) + a[i]^2`) and `bn_trim(out, 2 * na)`.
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

c0_subexpr! mulSqrExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT ]

c0_subexpr! mulSqrOffDiagExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT
  , letSkip 1, jnzF
  , letSkip 2, storeSkip 1
  , letSkip 2, loadSkip 1
  , letSkip 4
  , group, body 0, letSkip 1, jnzF
  , group, body 0, letSkip 1, jnzF
  , letSkip 2, storeSkip 1 ]

c0_subexpr! mulSqrFusedExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT
  , letSkip 1, jnzF
  , letSkip 2, storeSkip 1
  , letSkip 2, loadSkip 1
  , letSkip 4
  , group, body 0, letSkip 1, jnzF
  , group, body 0, letSkip 1, jnzF
  , letSkip 2, storeSkip 1
  , group, body 0, letSkip 2, jnzF ]

private theorem bv64_0_sq : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_sq : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_sq : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_3_sq : (3 : BitVec 64) = 3#64 := rfl
private theorem bv64_4_sq : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_8_sq : (8 : BitVec 64) = 8#64 := rfl
private theorem bv64_63_sq : (63 : BitVec 64) = 63#64 := rfl

private theorem bv64_sext1_sq : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
private theorem bv64_sext63_sq : BitVec.signExtend 64 (63 : BitVec 32) = 63#64 := rfl

local macro "step_addr" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_and_eq, LeanQbe.T.wp_let_shl_eq,
      LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_sext_eq,
      LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get,
      bv64_0_sq, bv64_1_sq, bv64_2_sq, bv64_3_sq, bv64_4_sq, bv64_8_sq, bv64_63_sq,
      bv64_sext1_sq, bv64_sext63_sq,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

private theorem wp_load_a_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨aXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ R) (i := i) hi (sep_cast hm (by ac_rfl))

private theorem wp_load_o_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨outXs[i]'hi, ?_, hk⟩
  simpa [haddr] using loadVal_array64 (R := array64 a aXs ⋆ R) (i := i) hi hm

private theorem wp_store_o_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ R) haddr hi hm hk

/-! ## 1. Address & Algebraic Helpers for `mulSqr_wp` -/

private theorem bv64_plus8_add (base : BitVec 64) (k : Nat) :
    (base + 8#64) + BitVec.ofNat 64 k * 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [bv64_mul8_ofNat_eq, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv64_ofNat_add_eq, show 8 + 8 * k = 8 * (k + 1) by omega]

private theorem bv64_plus8_add_d (base : BitVec 64) (k d : Nat) :
    (base + 8#64) + (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (k + d + 1)) := by
  rw [bv64_ofNat_add_eq, bv64_plus8_add]

private theorem bv64_off_si1 (base : BitVec 64) (si k : Nat) :
    (base + 8#64 * (BitVec.ofNat 64 si + 1#64)) + BitVec.ofNat 64 k * 8#64 =
      base + BitVec.ofNat 64 (8 * (si + 1 + k)) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq,
    bv64_8_mul_ofNat_eq, bv64_mul8_ofNat_eq, BitVec.add_assoc, bv64_ofNat_add_eq]
  congr 2; omega

private theorem bv64_off_si1_d (base : BitVec 64) (si k d : Nat) :
    (base + 8#64 * (BitVec.ofNat 64 si + 1#64)) + (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (si + 1 + k + d)) := by
  rw [bv64_ofNat_add_eq k d, bv64_off_si1]; congr 2; omega

private theorem bv64_off_2si1 (base : BitVec 64) (si k : Nat) :
    (base + 8#64 * (2#64 * BitVec.ofNat 64 si + 1#64)) + BitVec.ofNat 64 k * 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * si + 1 + k)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq,
    bv64_8_mul_ofNat_eq, bv64_mul8_ofNat_eq, BitVec.add_assoc, bv64_ofNat_add_eq]
  congr 2; omega

private theorem bv64_off_2si1_d (base : BitVec 64) (si k d : Nat) :
    (base + 8#64 * (2#64 * BitVec.ofNat 64 si + 1#64)) +
        (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * si + 1 + k + d)) := by
  rw [bv64_ofNat_add_eq k d, bv64_off_2si1]; congr 2; omega

private theorem bv64_2si_mul8 (si : Nat) :
    (2#64 * BitVec.ofNat 64 si) * 8#64 = BitVec.ofNat 64 (8 * (2 * si)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq, bv64_mul8_ofNat_eq]

private theorem bv64_2si1_mul8 (si : Nat) :
    (2#64 * BitVec.ofNat 64 si + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (2 * si + 1)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq, bv64_mul8_ofNat_eq]

private theorem sqr_row0_step1 {outP aP m0 carry s cy aj : Nat} {k : Nat}
    (hInv : outP + 2 ^ (64 * (k + 1)) * carry = 2 ^ 64 * (m0 * aP))
    (hStep : s + 2 ^ 64 * cy = aj * m0 + carry) :
    (outP + 2 ^ (64 * (k + 1)) * s) + 2 ^ (64 * (k + 2)) * cy =
      2 ^ 64 * (m0 * (aP + 2 ^ (64 * k) * aj)) := by
  have hp1 : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (k + 2)) = 2 ^ (64 * (k + 1)) * 2 ^ 64 := by
    rw [show 64 * (k + 2) = 64 * (k + 1) + 64 by omega, Nat.pow_add]
  rw [hp2]; rw [hp1] at hInv ⊢
  generalize (2 : Nat) ^ (64 * k) = Pk at hInv ⊢
  grind

private theorem sqr_row0_step4 {outP aP m0 carry s4 cy a4 : Nat} {k : Nat}
    (hInv : outP + 2 ^ (64 * (k + 1)) * carry = 2 ^ 64 * (m0 * aP))
    (hStep : s4 + 2 ^ 256 * cy = a4 * m0 + carry) :
    (outP + 2 ^ (64 * (k + 1)) * s4) + 2 ^ (64 * (k + 5)) * cy =
      2 ^ 64 * (m0 * (aP + 2 ^ (64 * k) * a4)) := by
  have hp1 : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (k + 5)) = 2 ^ (64 * (k + 1)) * 2 ^ 256 := by
    rw [show 64 * (k + 5) = 64 * (k + 1) + 256 by omega, Nat.pow_add]
  rw [hp2]; rw [hp1] at hInv ⊢
  generalize (2 : Nat) ^ (64 * k) = Pk at hInv ⊢
  grind

private theorem sqr_addmul_step1 {outPre outNew offPrev carry cy ai cur o0 aj aPre : Nat}
    {si k : Nat}
    (hSwap : outNew + 2 ^ (64 * (2 * si + 1 + k)) * cur =
      outPre + 2 ^ (64 * (2 * si + 1 + k)) * o0)
    (hStep : o0 + 2 ^ 64 * cy = cur + aj * ai + carry)
    (hInv : outPre + 2 ^ (64 * (2 * si + 1 + k)) * carry =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * aPre)) :
    outNew + 2 ^ (64 * (2 * si + 1 + (k + 1))) * cy =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * (aPre + 2 ^ (64 * k) * aj)) := by
  have hp1 : 2 ^ (64 * (2 * si + 1 + (k + 1))) = 2 ^ (64 * (2 * si + 1 + k)) * 2 ^ 64 := by
    rw [show 64 * (2 * si + 1 + (k + 1)) = 64 * (2 * si + 1 + k) + 64 by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (2 * si + 1 + k)) = 2 ^ (64 * (2 * si + 1)) * 2 ^ (64 * k) := by
    rw [Nat.mul_add, Nat.pow_add]
  rw [hp1]
  rw [hp2] at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * (2 * si + 1)) = Ps at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * k) = Pk at hSwap hInv ⊢
  grind

private theorem sqr_addmul_step4 {outPre outNew offPrev carry cy ai cur4 o4 a4 aPre : Nat}
    {si k : Nat}
    (hSwap : outNew + 2 ^ (64 * (2 * si + 1 + k)) * cur4 =
      outPre + 2 ^ (64 * (2 * si + 1 + k)) * o4)
    (hStep : o4 + 2 ^ 256 * cy = cur4 + a4 * ai + carry)
    (hInv : outPre + 2 ^ (64 * (2 * si + 1 + k)) * carry =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * aPre)) :
    outNew + 2 ^ (64 * (2 * si + 1 + (k + 4))) * cy =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * (aPre + 2 ^ (64 * k) * a4)) := by
  have hp1 : 2 ^ (64 * (2 * si + 1 + (k + 4))) = 2 ^ (64 * (2 * si + 1 + k)) * 2 ^ 256 := by
    rw [show 64 * (2 * si + 1 + (k + 4)) = 64 * (2 * si + 1 + k) + 256 by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (2 * si + 1 + k)) = 2 ^ (64 * (2 * si + 1)) * 2 ^ (64 * k) := by
    rw [Nat.mul_add, Nat.pow_add]
  rw [hp1]
  rw [hp2] at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * (2 * si + 1)) = Ps at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * k) = Pk at hSwap hInv ⊢
  grind

private theorem sqr_fused_inv_step {outP offP diagP ai s0 s1 w0 w1 : Nat}
    {cy0 cy2 sh0 sh2 si : Nat}
    (hInv : outP + (cy0 + sh0) * 2 ^ (64 * (2 * si)) = 2 * offP + diagP)
    (hStep : (s0 + 2 ^ 64 * s1) + (cy2 + sh2) * 2 ^ 128 =
      2 * (w0 + 2 ^ 64 * w1) + ai * ai + (cy0 + sh0)) :
    (outP + 2 ^ (64 * (2 * si)) * s0 + 2 ^ (64 * (2 * si + 1)) * s1) +
        (cy2 + sh2) * 2 ^ (64 * (2 * (si + 1))) =
      2 * (offP + 2 ^ (64 * (2 * si)) * w0 + 2 ^ (64 * (2 * si + 1)) * w1) +
        (diagP + 2 ^ (64 * (2 * si)) * (ai * ai)) := by
  have hp1 : 2 ^ (64 * (2 * si + 1)) = 2 ^ (64 * (2 * si)) * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.pow_add]
  have hp2 : 2 ^ (64 * (2 * (si + 1))) = 2 ^ (64 * (2 * si)) * 2 ^ 128 := by
    rw [show 64 * (2 * (si + 1)) = 64 * (2 * si) + 128 by omega, Nat.pow_add]
  rw [hp1, hp2]
  generalize (2 : Nat) ^ (64 * (2 * si)) = P at hInv ⊢
  grind

private theorem drop_eq_getElem2 {xs ys : List (BitVec 64)} {k : Nat}
    (hlen : xs.length = ys.length) (hk : k + 1 < xs.length) (hdrop : xs.drop k = ys.drop k) :
    xs[k]'(by omega) = ys[k]'(by omega) ∧ xs[k + 1]'hk = ys[k + 1]'(by omega) := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun l => l[0]?) hdrop
    simp [List.getElem?_drop, hlen, show k < ys.length by omega] at h
    exact h
  · have h := congrArg (fun l => l[1]?) hdrop
    simp [List.getElem?_drop, hlen, show k + 1 < ys.length by omega] at h
    exact h

private theorem set2_drop_succ2 {xs : List (BitVec 64)} {k : Nat} (v0 v1 : BitVec 64) :
    ((xs.set k v0).set (k + 1) v1).drop (k + 2) = xs.drop (k + 2) := by
  rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]

private theorem limbsVal_drop_take_succ {xs : List (BitVec 64)} {n off k : Nat}
    (h : off + k < n) (hn : n ≤ xs.length) :
    limbsVal (((xs.take n).drop off).take (k + 1)) =
      limbsVal (((xs.take n).drop off).take k) + 2 ^ (64 * k) * (xs[off + k]'(by omega)).toNat := by
  have hlen : ((xs.take n).drop off).length = n - off := by
    rw [List.length_drop, List.length_take_of_le hn]
  rw [limbsVal_take_succ (by omega : k < ((xs.take n).drop off).length)]
  simp [List.getElem_drop, List.getElem_take]

private theorem limbsVal_drop_take_add4 {xs : List (BitVec 64)} {n off k : Nat}
    (h : off + k + 4 ≤ n) (hn : n ≤ xs.length) :
    limbsVal (((xs.take n).drop off).take (k + 4)) =
      limbsVal (((xs.take n).drop off).take k) + 2 ^ (64 * k) *
        limbsVal [xs[off + k]'(by omega), xs[off + k + 1]'(by omega),
                  xs[off + k + 2]'(by omega), xs[off + k + 3]'(by omega)] := by
  have hlen : ((xs.take n).drop off).length = n - off := by
    rw [List.length_drop, List.length_take_of_le hn]
  rw [limbsVal_take_add4 ((xs.take n).drop off) (by omega)]
  simp [List.getElem_drop, List.getElem_take, Nat.add_assoc]

/-! ## 2. Fused Double+Diagonal & Off-Diagonal Sub-Proofs -/

private theorem mulSqrFused_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na b nb out : BitVec 64}
    {Q : Post [i64]} {X : XPost} {mSi : Mem 64}
    {aXs outXs outXs' : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnaGe2 : 2 ≤ na.toNat) (hna : na.toNat ≤ aXs.length)
    (hnout : na.toNat + na.toNat ≤ outXs.length) (hsum64 : na.toNat + na.toNat < 2 ^ 64)
    (hlen' : outXs'.length = outXs.length)
    (hOffInv : limbsVal (outXs'.take ((na.toNat - 1) + na.toNat)) =
      sqrOffDiagSum aXs na.toNat (na.toNat - 1))
    (hmSi : (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mSi)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let sq := limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat)
      let tn := limbLenNat sq
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sq →
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mulSqrFusedExpr a na b nb out) mSi := by
  unfold mulSqrFusedExpr
  dsimp only [LeanQbe.T.FC.Ext.exprJnzT, LeanQbe.T.FC.Ext.exprJnzF, LeanQbe.T.FC.Ext.exprLetK,
    LeanQbe.T.FC.Ext.exprLoadK, LeanQbe.T.FC.Ext.exprStoreK, LeanQbe.T.FC.Ext.exprGroupEntry,
    LeanQbe.T.FC.Ext.exprGroupBody, LeanQbe.T.FC.Ext.blocks_get_here, cast_eq, ↓reduceDIte]
  -- out[2 * na - 1] = 0
  step_addr
  have h2naSub1 : 2#64 * na - 1#64 = BitVec.ofNat 64 (2 * na.toNat - 1) := by
    have h2na : (2#64 * na).toNat = 2 * na.toNat := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h2na]; change 1 ≤ _; omega)),
      h2na, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine wp_store_o_sq (i := 2 * na.toNat - 1)
    (by dsimp only [Arg.val]; rw [h2naSub1, bv64_mul8_ofNat_eq]) (by omega) hmSi
    fun mPreF hmPreF => ?_
  let outOff := outXs'.set (2 * na.toNat - 1) 0#64
  have houtOffLen : outOff.length = outXs.length := by simp [outOff, hlen']
  have houtOffVal : limbsVal (outOff.take (2 * na.toNat)) =
      sqrOffDiagSum aXs na.toNat na.toNat := by
    dsimp only [outOff]
    have htake := limbsVal_take_set_succ outXs' 0#64 (i := 2 * na.toNat - 1) (by omega)
    rw [show (2 * na.toNat - 1) + 1 = 2 * na.toNat by omega] at htake
    rw [htake, show 2 * na.toNat - 1 = (na.toNat - 1) + na.toNat by omega,
      hOffInv, ← sqrOffDiagSum_self_eq_pred aXs (by omega)]
    simp
  -- Fused double + diagonal loop `while (si < na)` (state: `(si, sh_c, cy)`)
  refine wp_loop_inv
    (fun (ys : Tup Val [i64, i64, .bool]) mF =>
      ∃ iF outXsF, iF ≤ na.toNat ∧ ys.1 = BitVec.ofNat 64 iF ∧
        ys.2.1.toNat ≤ 1 ∧ outXsF.length = outXs.length ∧
        outXsF.drop (2 * iF) = outOff.drop (2 * iF) ∧
        limbsVal (outXsF.take (2 * iF)) +
            (ys.2.2.1.toNat + ys.2.1.toNat) * 2 ^ (64 * (2 * iF)) =
          2 * limbsVal (outOff.take (2 * iF)) + sqrDiagSum aXs iF ∧
        (array64 out outXsF ⋆ (array64 a aXs ⋆ R)) mF)
    (fun (ys : Tup Val [i64, i64, .bool]) _ => na.toNat - ys.1.toNat)
    (fun Jf hJf => by
      rw [wp_jump]
      exact hJf (0#64, 0#64, false, ()) mPreF
        ⟨0, outOff, Nat.zero_le _, rfl, by decide, houtOffLen, rfl,
          by simp [sqrDiagSum], hmPreF⟩)
    ?_
  rintro Jf ⟨iBv, sh_c, cy, ⟨⟩⟩ mF ⟨iF, outXsF, hiFLe, hiFEq, hshLe, hlenF, hDropF,
    hFusedInv, hmF⟩ hRecF
  dsimp only at hiFEq; subst hiFEq
  have hiFToNat : (BitVec.ofNat 64 iF).toNat = iF :=
    ArrayCursorInv.toNat_ofNat_lt (by omega)
  step_addr
  by_cases hltF : iF < na.toNat
  · have hultFT : (BitVec.ofNat 64 iF).ult na = true := by
      rw [BitVec.ult, decide_eq_true_eq, hiFToNat]; exact hltF
    refine wp_jnz_true hultFT ?_
    step_addr
    refine wp_load_a_sq (i := iF)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) (by omega) hmF ?_
    refine wp_umulw_mk _ _ _ fun dlo dhi hdmul => ?_
    step_addr
    refine wp_load_o_sq (i := 2 * iF)
      (by dsimp only [Arg.val]; rw [bv64_2si_mul8]) (by omega) hmF ?_
    step_addr
    refine wp_load_o_sq (i := 2 * iF + 1)
      (by dsimp only [Arg.val]; rw [bv64_2si1_mul8]) (by omega) hmF ?_
    step_addr
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    refine wp_addc_mk _ _ _ _ fun s0 cy1 ha0 => ?_
    refine wp_addc_mk _ _ _ _ fun s1 cy2 ha1 => ?_
    step_addr
    refine wp_store_o_sq (i := 2 * iF)
      (by dsimp only [Arg.val]; rw [bv64_2si_mul8]) (by omega) hmF fun m1 hm1 => ?_
    step_addr
    refine wp_store_o_sq (i := 2 * iF + 1)
      (by dsimp only [Arg.val]; rw [bv64_2si1_mul8]) (by simp [hlenF]; omega) hm1
      fun m2 hm2 => ?_
    step_addr
    rw [wp_jump]; dsimp only [Arg.val, vals]; rw [bv64_ofNat_add_eq iF 1]
    have ⟨hw0, hw1⟩ := drop_eq_getElem2 (k := 2 * iF) (by omega) (by omega) hDropF
    have hshl1 : ∀ x : BitVec 64,
        x <<< ((1#64 : BitVec 64).toNat % 64) = x <<< (1#64 : BitVec 64) :=
      fun _ => rfl
    have hshr63 : ∀ x : BitVec 64,
        x >>> ((63#64 : BitVec 64).toNat % 64) = x >>> (63#64 : BitVec 64) :=
      fun _ => rfl
    have hstep := sqr_fused_step_nat hshLe (by simpa [Arg.val] using hdmul)
      (by simpa [Arg.val, hshl1] using ha0)
      (by simpa [Arg.val, hshl1, hshr63] using ha1)
    rw [hshr63]
    refine hRecF (BitVec.ofNat 64 (iF + 1), outXsF[2 * iF + 1]'(by omega) >>> 63#64,
        cy2, ()) m2 ?_
      ⟨iF + 1, (outXsF.set (2 * iF) s0).set (2 * iF + 1) s1, hltF, rfl, hstep.2,
        by simp [hlenF], ?_, ?_, hm2⟩
    · show na.toNat - (BitVec.ofNat 64 (iF + 1)).toNat <
          na.toNat - (BitVec.ofNat 64 iF).toNat
      rw [hiFToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
    · rw [show 2 * (iF + 1) = 2 * iF + 2 by omega, set2_drop_succ2,
        show 2 * iF + 2 = (2 * iF) + 2 from rfl, ← List.drop_drop, hDropF, List.drop_drop]
    · rw [show 2 * (iF + 1) = (2 * iF + 1) + 1 by omega,
        limbsVal_take_set_succ (outXsF.set (2 * iF) s0) s1 (by simp [hlenF]; omega),
        limbsVal_take_set_succ outXsF s0 (by omega),
        limbsVal_take_succ (xs := outOff) (i := 2 * iF + 1) (by omega),
        limbsVal_take_succ (xs := outOff) (i := 2 * iF) (by omega),
        sqrDiagSum, getElem!_pos aXs iF (by omega), ← hw0, ← hw1]
      exact sqr_fused_inv_step hFusedInv hstep.1
  · have hiFEqNa : iF = na.toNat := by omega
    subst hiFEqNa
    have hultFF : (BitVec.ofNat 64 na.toNat).ult na = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hiFToNat]; omega
    refine wp_jnz_false hultFF ?_
    step_addr
    have h2naEq : 2#64 * na = BitVec.ofNat 64 (2 * na.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        BitVec.toNat_ofNat]
    rw [h2naEq]
    have hFinalSq : limbsVal (outXsF.take (2 * na.toNat)) =
        limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) := by
      rw [houtOffVal, sqr_decomp_nat aXs na.toNat hna] at hFusedInv
      have hltSq : limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) <
          2 ^ (64 * (2 * na.toNat)) := by
        have haLt := limbsVal_lt_pow (aXs.take na.toNat)
        rw [List.length_take_of_le hna] at haLt
        have hmul := Nat.mul_lt_mul'' haLt haLt
        rwa [← Nat.pow_add, show 64 * na.toNat + 64 * na.toNat = 64 * (2 * na.toNat) by
          omega] at hmul
      rw [Nat.add_comm] at hFusedInv
      exact drop_high_carry hFusedInv hltSq
    exact bn_trim_tail_wp hTrim (nMax := 2 * na.toNat) (by omega) (by omega) hmF hFinalSq
      fun hLenLe hTakeEq =>
        hQ outXsF mF hlenF (by rw [hlenF] at hLenLe; exact hLenLe) hTakeEq hmF

private theorem mulSqrOffDiag_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na b nb out : BitVec 64}
    {Q : Post [i64]} {X : XPost} {mR0 : Mem 64}
    {aXs outXs outXsR0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnaGe2 : 2 ≤ na.toNat) (hna : na.toNat ≤ aXs.length)
    (hnout : na.toNat + na.toNat ≤ outXs.length) (hsum64 : na.toNat + na.toNat < 2 ^ 64)
    (hlenR0 : outXsR0.length = outXs.length)
    (hRow0 : limbsVal (outXsR0.take (1 + na.toNat)) = sqrOffDiagSum aXs na.toNat 1)
    (hmR0 : (array64 out outXsR0 ⋆ (array64 a aXs ⋆ R)) mR0)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let sq := limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat)
      let tn := limbLenNat sq
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sq →
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mulSqrOffDiagExpr a na b nb out) mR0 := by
  unfold mulSqrOffDiagExpr
  dsimp only [LeanQbe.T.FC.Ext.exprJnzT, LeanQbe.T.FC.Ext.exprJnzF, LeanQbe.T.FC.Ext.exprLetK,
    LeanQbe.T.FC.Ext.exprLoadK, LeanQbe.T.FC.Ext.exprStoreK, LeanQbe.T.FC.Ext.exprGroupEntry,
    LeanQbe.T.FC.Ext.exprGroupBody, LeanQbe.T.FC.Ext.blocks_get_here, cast_eq, ↓reduceDIte]
  have hlen0Eq : (na - 1#64).toNat = na.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ na.toNat; omega))]; rfl
  -- Outer off-diagonal loop `while (si + 1 < na)` (si = 1 .. na - 1)
  refine wp_cursor_up_loop 1 (na.toNat - 1) (by omega) (α := List (BitVec 64))
    (fun si outXs' mSi => outXs'.length = outXs.length ∧
      limbsVal (outXs'.take (si + na.toNat)) = sqrOffDiagSum aXs na.toNat si ∧
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mSi)
    (fun Jsi hJsi => by
      rw [wp_jump]
      exact hJsi outXsR0 mR0 (by omega) ⟨hlenR0, hRow0, hmR0⟩)
    ?_
  intro Jsi si outXs' mSi hsiLe hsiLt64 hsiToNat ⟨hlen', hOffInv, hmSi⟩ hRecSi
  step_addr
  have hsi1ToNat : (BitVec.ofNat 64 si + 1#64).toNat = si + 1 := by
    rw [bv64_ofNat_add_eq, ArrayCursorInv.toNat_ofNat_lt (by omega)]
  by_cases hltSi : si + 1 < na.toNat
  · have hultSiT : (BitVec.ofNat 64 si + 1#64).ult na = true := by
      rw [BitVec.ult, decide_eq_true_eq, hsi1ToNat]; exact hltSi
    refine wp_jnz_true hultSiT ?_
    step_addr
    refine wp_load_a_sq (i := si)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) (by omega) hmSi ?_
    step_addr
    let ai := aXs[si]'(by omega)
    let rLen := na.toNat - 1 - si
    let rLenBv := (na - 1#64) - BitVec.ofNat 64 si
    have hrLenEq : rLenBv.toNat = rLen := by
      dsimp only [rLenBv, rLen]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlen0Eq, hsiToNat]; omega)),
        hlen0Eq, hsiToNat]
    let rLen4Bv := rLenBv &&& 0xfffffffffffffffc#64
    let rLen4 := rLen4Bv.toNat
    have hrLen4Eq : rLen4 = rLen - rLen % 4 := by
      dsimp only [rLen4, rLen4Bv]; rw [bv64_and_neg4_toNat, hrLenEq]
    have hrLen4Dvd : rLen4 % 4 = 0 := by omega
    have hrLen4Le : rLen4 ≤ rLen := by omega
    -- Inner 4x dual-carry addmul_1 loop `while (k < rLen4)`
    refine wp_loop_inv
      (fun (ys : Tup Val [i64, i64]) mIn =>
        ∃ kNat outXs'', kNat ≤ rLen4 ∧ kNat % 4 = 0 ∧ ys.2.1 = BitVec.ofNat 64 kNat ∧
          outXs''.length = outXs.length ∧
          limbsVal (outXs''.take (si + na.toNat)) +
              2 ^ (64 * (2 * si + 1 + kNat)) * ys.1.toNat =
            sqrOffDiagSum aXs na.toNat si +
              2 ^ (64 * (2 * si + 1)) *
                (ai.toNat * limbsVal (((aXs.take na.toNat).drop (si + 1)).take kNat)) ∧
          (array64 out outXs'' ⋆ (array64 a aXs ⋆ R)) mIn)
      (fun (ys : Tup Val [i64, i64]) _ => rLen4 - ys.2.1.toNat)
      (fun Jk4 hJk4 => by
        rw [wp_jump]
        exact hJk4 (0#64, 0#64, ()) mSi
          ⟨0, outXs', Nat.zero_le _, rfl, rfl, hlen', by simp [hOffInv], hmSi⟩)
      ?_
    rintro Jk4 ⟨carry, kBv, ⟨⟩⟩ mIn ⟨kNat, outXs'', hkLe4, hkDvd4, hkEq4, hlen'', hInInv,
      hmIn⟩ hRecK4
    dsimp only at hkEq4; subst hkEq4
    have hkToNat4 : (BitVec.ofNat 64 kNat).toNat = kNat :=
      ArrayCursorInv.toNat_ofNat_lt (by omega)
    step_addr
    by_cases hltK4 : kNat < rLen4
    · have hultK4T : (BitVec.ofNat 64 kNat).ult rLen4Bv = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat4]; exact hltK4
      refine wp_jnz_true hultK4T ?_
      have hk4Le4 : kNat + 4 ≤ rLen4 := by omega
      have hadd4 : BitVec.ofNat 64 kNat + 4#64 = BitVec.ofNat 64 (kNat + 4) :=
        bv64_ofNat_add_eq kNat 4
      -- Limb 0
      step_addr
      refine wp_load_a_sq (i := si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_si1 a si kNat) (by omega) hmIn ?_
      refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
      refine wp_addc_mk _ _ _ _ fun t0 ox0 ht0 => ?_
      step_addr
      refine wp_load_o_sq (i := 2 * si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_2si1 out si kNat) (by omega) hmIn ?_
      refine wp_addc_mk _ _ _ _ fun o0 cx0 ho0 => ?_
      step_addr
      refine wp_store_o_sq (i := 2 * si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_2si1 out si kNat) (by omega) hmIn
        fun m1 hm1 => ?_
      -- Limb 1
      step_addr
      refine wp_load_a_sq (i := si + 1 + kNat + 1)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 1) (by omega) hm1 ?_
      refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
      refine wp_addc_mk _ _ _ _ fun t1 ox1 ht1 => ?_
      step_addr
      refine wp_load_o_sq (i := 2 * si + 1 + kNat + 1)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 1)
        (by simp [hlen'']; omega) hm1 ?_
      refine wp_addc_mk _ _ _ _ fun o1 cx1 ho1 => ?_
      step_addr
      refine wp_store_o_sq (i := 2 * si + 1 + kNat + 1)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 1)
        (by simp [hlen'']; omega) hm1 fun m2 hm2 => ?_
      -- Limb 2
      step_addr
      refine wp_load_a_sq (i := si + 1 + kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 2) (by omega) hm2 ?_
      refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
      refine wp_addc_mk _ _ _ _ fun t2 ox2 ht2 => ?_
      step_addr
      refine wp_load_o_sq (i := 2 * si + 1 + kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 2)
        (by simp [hlen'']; omega) hm2 ?_
      refine wp_addc_mk _ _ _ _ fun o2 cx2 ho2 => ?_
      step_addr
      refine wp_store_o_sq (i := 2 * si + 1 + kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 2)
        (by simp [hlen'']; omega) hm2 fun m3 hm3 => ?_
      -- Limb 3
      step_addr
      refine wp_load_a_sq (i := si + 1 + kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 3) (by omega) hm3 ?_
      refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
      refine wp_addc_mk _ _ _ _ fun t3 ox3 ht3 => ?_
      step_addr
      refine wp_load_o_sq (i := 2 * si + 1 + kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 3)
        (by simp [hlen'']; omega) hm3 ?_
      refine wp_addc_mk _ _ _ _ fun o3 cx3 ho3 => ?_
      step_addr
      refine wp_store_o_sq (i := 2 * si + 1 + kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 3)
        (by simp [hlen'']; omega) hm3 fun m4 hm4 => ?_
      -- Carry merge
      refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
      refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
      have hE1 : (outXs''.set (2 * si + 1 + kNat) o0)[2 * si + 1 + kNat + 1]'(
          by simp [hlen'']; omega) = outXs''[2 * si + 1 + kNat + 1]'(by omega) := by
        rw [List.getElem_set_ne (by omega)]
      have hE2 : ((outXs''.set (2 * si + 1 + kNat) o0).set (2 * si + 1 + kNat + 1) o1)[
          2 * si + 1 + kNat + 2]'(by simp [hlen'']; omega) =
          outXs''[2 * si + 1 + kNat + 2]'(by omega) := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hE3 : (((outXs''.set (2 * si + 1 + kNat) o0).set (2 * si + 1 + kNat + 1) o1).set
          (2 * si + 1 + kNat + 2) o2)[2 * si + 1 + kNat + 3]'(by simp [hlen'']; omega) =
          outXs''[2 * si + 1 + kNat + 3]'(by omega) := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega)]
      simp only [Arg.val] at ho1 ho2 ho3
      rw [hE1] at ho1; rw [hE2] at ho2; rw [hE3] at ho3
      have hStep4 := addmul1_step4_nat hm0' hm1' hm2' hm3'
        (by simpa [Arg.val] using ht0) (by simpa [Arg.val] using ho0)
        (by simpa [Arg.val] using ht1) ho1
        (by simpa [Arg.val] using ht2) ho2
        (by simpa [Arg.val] using ht3) ho3
        (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc1)
        (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc2)
      step_addr
      rw [wp_jump]; dsimp only [Arg.val, vals]; rw [hadd4]
      refine hRecK4 (c2, BitVec.ofNat 64 (kNat + 4), ()) m4 ?_
        ⟨kNat + 4, _, hk4Le4, by omega, rfl, by simp [hlen''], ?_, hm4⟩
      · show rLen4 - (BitVec.ofNat 64 (kNat + 4)).toNat < rLen4 - (BitVec.ofNat 64 kNat).toNat
        rw [hkToNat4, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
      · rw [limbsVal_drop_take_add4 (xs := aXs) (n := na.toNat) (off := si + 1) (k := kNat)
          (by omega) hna]
        exact sqr_addmul_step4
          (limbsVal_set4_window outXs'' o0 o1 o2 o3 (i := 2 * si + 1 + kNat)
            (M := si + na.toNat) (by omega) (by omega))
          hStep4 hInInv
    · have hkEqR4 : kNat = rLen4 := by omega
      subst hkEqR4
      have hultK4F : (BitVec.ofNat 64 rLen4).ult rLen4Bv = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat4]; omega
      refine wp_jnz_false hultK4F ?_
      -- Inner 1x tail loop `while (k < rLen)`
      refine wp_pair_up_loop rLen4 rLen (by omega) (α := List (BitVec 64))
        (fun k carryT outXsT mT => outXsT.length = outXs.length ∧
          limbsVal (outXsT.take (si + na.toNat)) +
              2 ^ (64 * (2 * si + 1 + k)) * carryT.toNat =
            sqrOffDiagSum aXs na.toNat si +
              2 ^ (64 * (2 * si + 1)) *
                (ai.toNat * limbsVal (((aXs.take na.toNat).drop (si + 1)).take k)) ∧
          (array64 out outXsT ⋆ (array64 a aXs ⋆ R)) mT)
        (fun Jkt hJkt => by
          rw [wp_jump]
          exact hJkt carry outXs'' mIn hrLen4Le ⟨hlen'', hInInv, hmIn⟩)
        ?_
      intro Jkt k carryT outXsT mT hkLeT hkLt64T hkToNatT ⟨hlenT', hInInvT, hmT'⟩ hRecKt
      step_addr
      by_cases hltKt : k < rLen
      · have hultKtT : (BitVec.ofNat 64 k).ult rLenBv = true := by
          rw [BitVec.ult, decide_eq_true_eq, hkToNatT, hrLenEq]; exact hltKt
        refine wp_jnz_true hultKtT ?_
        step_addr
        refine wp_load_a_sq (i := si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_si1 a si k) (by omega) hmT' ?_
        refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
        refine wp_addc_mk _ _ _ _ fun t0 ox ht0 => ?_
        step_addr
        refine wp_load_o_sq (i := 2 * si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_2si1 out si k) (by omega) hmT' ?_
        refine wp_addc_mk _ _ _ _ fun o0 cx ho0 => ?_
        step_addr
        refine wp_store_o_sq (i := 2 * si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_2si1 out si k) (by omega) hmT'
          fun m1 hm1 => ?_
        refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
        refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
        step_addr
        rw [wp_jump]
        refine hRecKt c2 (outXsT.set (2 * si + 1 + k) o0) m1 hltKt
          ⟨by simp [hlenT'], ?_, hm1⟩
        rw [limbsVal_drop_take_succ (xs := aXs) (n := na.toNat) (off := si + 1) (k := k)
          (by omega) hna]
        exact sqr_addmul_step1
          (limbsVal_take_set_of_lt outXsT o0 (p := 2 * si + 1 + k) (M := si + na.toNat)
            (by omega) (by omega))
          (addmul1_step1_nat hmul (by simpa [Arg.val] using ht0)
            (by simpa [Arg.val] using ho0)
            (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc1)
            (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc2))
          hInInvT
      · have hkEqR : k = rLen := by omega
        subst hkEqR
        have hultKtF : (BitVec.ofNat 64 rLen).ult rLenBv = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hkToNatT, hrLenEq]; omega
        refine wp_jnz_false hultKtF ?_
        step_addr
        have hsinaEq : BitVec.ofNat 64 si + na = BitVec.ofNat 64 (si + na.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        refine wp_store_o_sq (i := si + na.toNat)
          (by dsimp only [Arg.val]; rw [hsinaEq, bv64_mul8_ofNat_eq]) (by omega) hmT'
          fun mRow hmRow => ?_
        step_addr
        rw [wp_jump]
        refine hRecSi (outXsT.set (si + na.toNat) carryT) mRow (by omega)
          ⟨by simp [hlenT'], ?_, hmRow⟩
        have htkAll : ((aXs.take na.toNat).drop (si + 1)).take rLen =
            (aXs.take na.toNat).drop (si + 1) := by
          apply List.take_of_length_le
          rw [List.length_drop, List.length_take_of_le hna]; dsimp only [rLen]; omega
        have hidxEq : 2 * si + 1 + rLen = si + na.toNat := by dsimp only [rLen]; omega
        rw [hidxEq] at hInInvT
        rw [show si + 1 + na.toNat = (si + na.toNat) + 1 by omega,
          limbsVal_take_set_succ outXsT carryT (by omega),
          hInInvT, htkAll, sqrOffDiagSum, getElem!_pos aXs si (by omega)]
  · have hsiEq : si = na.toNat - 1 := by omega
    subst hsiEq
    have hultSiF : (BitVec.ofNat 64 (na.toNat - 1) + 1#64).ult na = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hsi1ToNat]; omega
    refine wp_jnz_false hultSiF ?_
    exact mulSqrFused_wp hTrim (b := b) (nb := nb)
      hnaGe2 hna hnout hsum64 hlen' hOffInv hmSi hQ

/-! ## 3. Main Non-Vacuous `mulSqr_wp` Theorem -/

/-- Non-vacuous WP soundness proof for `mulSqrExpr` (`a == b && na == nb`, `1 ≤ na`). -/
public theorem mulSqr_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na b nb out : BitVec 64}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnaPos : 0 < na.toNat) (hna : na.toNat ≤ aXs.length)
    (hnout : na.toNat + na.toNat ≤ outXs.length) (hsum64 : na.toNat + na.toNat < 2 ^ 64)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let sq := limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat)
      let tn := limbLenNat sq
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sq →
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mulSqrExpr a na b nb out) m := by
  unfold mulSqrExpr
  dsimp only [LeanQbe.T.FC.Ext.exprJnzT, LeanQbe.T.FC.Ext.exprJnzF, LeanQbe.T.FC.Ext.exprLetK,
    LeanQbe.T.FC.Ext.exprGroupEntry, LeanQbe.T.FC.Ext.exprGroupBody,
    LeanQbe.T.FC.Ext.blocks_get_here, cast_eq, ↓reduceDIte]
  step_addr
  by_cases hna1 : na.toNat = 1
  · have hnaEq1 : na = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hna1)
    have hcond : (na == 1#64) = true := by rw [hnaEq1]; rfl
    refine wp_jnz_true hcond ?_
    step_addr
    refine wp_load_a_sq (i := 0) rfl (by omega) hm ?_
    refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
    step_addr
    refine wp_store_o_sq (i := 0) rfl (by omega) hm fun m1 hm1 => ?_
    step_addr
    refine wp_store_o_sq (i := 1) rfl (by simp; omega) hm1 fun m2 hm2 => ?_
    have ha1 : aXs.take na.toNat = [aXs[0]'(by omega)] := by
      rw [hna1, show 1 = 0 + 1 from rfl, List.take_succ_eq_append_getElem (by omega)]; rfl
    have htake2 : limbsVal (((outXs.set 0 lo).set 1 hi).take 2) =
        limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) := by
      rw [show 2 = 1 + 1 from rfl, limbsVal_take_set_succ (outXs.set 0 lo) hi (by simp; omega),
        limbsVal_take_set_succ outXs lo (by omega), limbsVal_take_zero, Nat.zero_add,
        Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one, ha1,
        limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
      have h := hmul; dsimp only [Arg.val] at h; omega
    exact bn_trim_tail_wp hTrim (nMax := 2) (by decide) (by simp; omega) hm2 htake2
      fun hLenLe hTakeEq => hQ _ m2 (by simp) (by simpa using hLenLe) hTakeEq hm2
  · have hnaGe2 : 2 ≤ na.toNat := by omega
    have hnaNe1 : (na == 1#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; simp [hna1] at this
    refine wp_jnz_false hnaNe1 ?_
    -- out[0] = 0; Row 0: mul_1 of a[1..na-1] by a[0] into out[1..na-1], out[na] = carry0
    step_addr
    refine wp_store_o_sq (i := 0) rfl (by omega) hm fun m0 hm0 => ?_
    step_addr
    refine wp_load_a_sq (i := 0) rfl (by omega) hm0 ?_
    step_addr
    let av0 := aXs[0]'(by omega)
    let out0 := outXs.set 0 0#64
    have hout0Len : out0.length = outXs.length := List.length_set
    have hlen0Eq : (na - 1#64).toNat = na.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ na.toNat; omega))]; rfl
    let len0Bv := na - 1#64
    let len0 := na.toNat - 1
    let len0_4Bv := len0Bv &&& 0xfffffffffffffffc#64
    let len0_4 := len0_4Bv.toNat
    have hlen0_4Eq : len0_4 = len0 - len0 % 4 := by
      dsimp only [len0_4, len0_4Bv, len0Bv, len0]; rw [bv64_and_neg4_toNat, hlen0Eq]
    have hlen0_4Dvd : len0_4 % 4 = 0 := by omega
    have hlen0_4Le : len0_4 ≤ len0 := by omega
    -- Row 0, 4x loop `while (k0 < len0_4)`
    refine wp_loop_inv
      (fun (ys : Tup Val [i64, i64]) mL =>
        ∃ kNat outXs0, kNat ≤ len0_4 ∧ kNat % 4 = 0 ∧ ys.2.1 = BitVec.ofNat 64 kNat ∧
          outXs0.length = outXs.length ∧
          limbsVal (outXs0.take (kNat + 1)) + 2 ^ (64 * (kNat + 1)) * ys.1.toNat =
            2 ^ 64 * (av0.toNat * limbsVal (((aXs.take na.toNat).drop 1).take kNat)) ∧
          (array64 out outXs0 ⋆ (array64 a aXs ⋆ R)) mL)
      (fun (ys : Tup Val [i64, i64]) _ => len0_4 - ys.2.1.toNat)
      (fun J0 hJ0 => by
        rw [wp_jump]
        refine hJ0 (0#64, 0#64, ()) m0 ⟨0, out0, Nat.zero_le _, rfl, rfl, hout0Len, ?_, hm0⟩
        have h0 := limbsVal_take_set_succ outXs 0#64 (i := 0) (by omega)
        simp [out0, h0])
      ?_
    rintro J0 ⟨carry0, k0Bv, ⟨⟩⟩ mL ⟨kNat, outXs0, hkLe, hkDvd, hkEq, hlen0', hInv0, hmL⟩ hRec0
    dsimp only at hkEq; subst hkEq
    have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat := ArrayCursorInv.toNat_ofNat_lt (by omega)
    step_addr
    by_cases hlt0 : kNat < len0_4
    · have hult0T : (BitVec.ofNat 64 kNat).ult len0_4Bv = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact hlt0
      refine wp_jnz_true hult0T ?_
      have hk4Le : kNat + 4 ≤ len0_4 := by omega
      have hadd4 : BitVec.ofNat 64 kNat + 4#64 = BitVec.ofNat 64 (kNat + 4) :=
        bv64_ofNat_add_eq kNat 4
      -- Limb 0
      step_addr
      refine wp_load_a_sq (i := kNat + 1)
        (by dsimp only [Arg.val]; rw [bv64_plus8_add]) (by omega) hmL ?_
      refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
      refine wp_addc_mk _ _ _ _ fun s0 c0 ha0 => ?_
      step_addr
      refine wp_store_o_sq (i := kNat + 1)
        (by dsimp only [Arg.val]; rw [bv64_plus8_add]) (by omega) hmL fun m1 hm1 => ?_
      -- Limb 1
      step_addr
      refine wp_load_a_sq (i := kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 1) (by omega) hm1 ?_
      refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
      refine wp_addc_mk _ _ _ _ fun s1 c1 ha1 => ?_
      step_addr
      refine wp_store_o_sq (i := kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 1) (by simp [hlen0']; omega) hm1
        fun m2 hm2 => ?_
      -- Limb 2
      step_addr
      refine wp_load_a_sq (i := kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 2) (by omega) hm2 ?_
      refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
      refine wp_addc_mk _ _ _ _ fun s2 c2 ha2 => ?_
      step_addr
      refine wp_store_o_sq (i := kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 2) (by simp [hlen0']; omega) hm2
        fun m3 hm3 => ?_
      -- Limb 3
      step_addr
      refine wp_load_a_sq (i := kNat + 4)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 3) (by omega) hm3 ?_
      refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
      refine wp_addc_mk _ _ _ _ fun s3 c3 ha3 => ?_
      step_addr
      refine wp_store_o_sq (i := kNat + 4)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 3) (by simp [hlen0']; omega) hm3
        fun m4 hm4 => ?_
      refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
      step_addr
      rw [wp_jump]; dsimp only [Arg.val, vals]; rw [hadd4]
      refine hRec0 (cy, BitVec.ofNat 64 (kNat + 4), ()) m4 ?_
        ⟨kNat + 4, _, hk4Le, by omega, rfl, by simp [hlen0'], ?_, hm4⟩
      · show len0_4 - (BitVec.ofNat 64 (kNat + 4)).toNat < len0_4 - (BitVec.ofNat 64 kNat).toNat
        rw [hkToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
      · dsimp only [Arg.val]
        have hset4 := limbsVal_set4_take outXs0 s0 s1 s2 s3 (i := kNat + 1) (by omega)
        have ha4 := limbsVal_drop_take_add4 (xs := aXs) (n := na.toNat) (off := 1) (k := kNat)
          (by omega) hna
        rw [show kNat + 4 + 1 = kNat + 1 + 4 by omega,
          show (kNat + 1) + 1 = kNat + 2 by omega,
          show (kNat + 1) + 2 = kNat + 3 by omega,
          show (kNat + 1) + 3 = kNat + 4 by omega] at hset4 ⊢
        rw [hset4, ha4]
        have hstep := mul1_step4_nat hm0' hm1' hm2' hm3'
          (by simpa [Arg.val] using ha0) (by simpa [Arg.val] using ha1)
          (by simpa [Arg.val] using ha2) (by simpa [Arg.val] using ha3)
          (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcy)
        simp only [show 1 + kNat = kNat + 1 by omega]
        exact sqr_row0_step4 hInv0 hstep
    · have hkEq4 : kNat = len0_4 := by omega
      subst hkEq4
      have hult0F : (BitVec.ofNat 64 len0_4).ult len0_4Bv = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; omega
      refine wp_jnz_false hult0F ?_
      -- Row 0, 1x tail loop `while (k0 < len0)`
      refine wp_pair_up_loop len0_4 len0 (by omega) (α := List (BitVec 64))
        (fun k carryT outXsT mT => outXsT.length = outXs.length ∧
          limbsVal (outXsT.take (k + 1)) + 2 ^ (64 * (k + 1)) * carryT.toNat =
            2 ^ 64 * (av0.toNat * limbsVal (((aXs.take na.toNat).drop 1).take k)) ∧
          (array64 out outXsT ⋆ (array64 a aXs ⋆ R)) mT)
        (fun J0t hJ0t => by
          rw [wp_jump]
          exact hJ0t carry0 outXs0 mL hlen0_4Le ⟨hlen0', hInv0, hmL⟩)
        ?_
      intro J0t k carryT outXsT mT hkLeT hkLt64T hkToNatT ⟨hlenT, hInvT, hmT⟩ hRec0t
      step_addr
      by_cases hltT : k < len0
      · have hultTT : (BitVec.ofNat 64 k).ult len0Bv = true := by
          rw [BitVec.ult, decide_eq_true_eq, hkToNatT, hlen0Eq]; exact hltT
        refine wp_jnz_true hultTT ?_
        step_addr
        refine wp_load_a_sq (i := k + 1)
          (by dsimp only [Arg.val]; rw [bv64_plus8_add]) (by omega) hmT ?_
        refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
        refine wp_addc_mk _ _ _ _ fun s c hadd => ?_
        step_addr
        refine wp_store_o_sq (i := k + 1)
          (by dsimp only [Arg.val]; rw [bv64_plus8_add]) (by omega) hmT fun m1 hm1 => ?_
        refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
        step_addr
        rw [wp_jump]
        refine hRec0t cy (outXsT.set (k + 1) s) m1 hltT ⟨by simp [hlenT], ?_, hm1⟩
        have hset1 := limbsVal_take_set_succ outXsT s (i := k + 1) (by omega)
        have ha1 := limbsVal_drop_take_succ (xs := aXs) (n := na.toNat) (off := 1) (k := k)
          (by omega) hna
        rw [show k + 1 + 1 = k + 2 by omega] at hset1 ⊢
        rw [hset1, ha1]
        simp only [show 1 + k = k + 1 by omega]
        exact sqr_row0_step1 hInvT (mul1_step1_nat hmul (by simpa [Arg.val] using hadd)
          (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcy))
      · have hkEqLen0 : k = len0 := by omega
        subst hkEqLen0
        have hultTF : (BitVec.ofNat 64 len0).ult len0Bv = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hkToNatT, hlen0Eq]; omega
        refine wp_jnz_false hultTF ?_
        step_addr
        refine wp_store_o_sq (i := na.toNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_eq_r]) (by omega) hmT fun mR0 hmR0 => ?_
        have hRow0 : limbsVal ((outXsT.set na.toNat carryT).take (1 + na.toNat)) =
            sqrOffDiagSum aXs na.toNat 1 := by
          have htkAll : ((aXs.take na.toNat).drop 1).take len0 = (aXs.take na.toNat).drop 1 := by
            apply List.take_of_length_le
            rw [List.length_drop, List.length_take_of_le hna]; dsimp only [len0]; omega
          have hnaLen : na.toNat = len0 + 1 := by dsimp only [len0]; omega
          have htake := limbsVal_take_set_succ outXsT carryT (i := na.toNat) (by omega)
          rw [show 1 + na.toNat = na.toNat + 1 by omega, htake]
          rw [← hnaLen] at hInvT
          rw [hInvT, htkAll]
          simp only [sqrOffDiagSum, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
            getElem!_pos aXs 0 (by omega), av0]
        exact mulSqrOffDiag_wp hTrim (b := b) (nb := nb)
          hnaGe2 hna hnout hsum64 (by simp [hlenT]) hRow0 hmR0 hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
