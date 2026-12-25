/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Exact Total-Correctness 128-bit GCD, Division, & 4-Limb Decode WP Proofs

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) exact total-correctness WP proofs for:
* `26a`: `brep_vk_gcd_u128_wp` (exact `vkPolyU128 glo ghi = Nat.gcd a b`)
* `26b`: `brep_vk_div_u128_bounded_wp` (exact `if d = 0 ∨ n / d > maxQ then 0xFF..F else n / d`)
* `26c`: `brep_vk_decode_pbt_hom4_wp` (exact `rc = 1 ↔ Valid ∧ InBounds` & exact reduced words)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure BitVec 128-bit Arithmetic, GCD, & Definitional Stepping Helpers -/

private theorem nat_or_mul_pow2_eq_add (k a b : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm a (b * 2 ^ k)]
  by_cases hik : i < k
  · have hpow : 2 ^ k = 2 * 2 ^ (k - 1 - i) * 2 ^ i := by
      have h1 : 2 * 2 ^ (k - 1 - i) = 2 ^ (k - i) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [h1, ← Nat.pow_add]; congr 1; omega
    have hb0 : (b * 2 ^ k).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
      have : (b * (2 * 2 ^ (k - 1 - i))) % 2 = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]; omega
      simp [this]
    rw [hb0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm (b * (2 * 2 ^ (k - 1 - i)) * 2 ^ i),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have hmod : (a / 2 ^ i + b * (2 * 2 ^ (k - 1 - i))) % 2 = (a / 2 ^ i) % 2 := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]; omega
    rw [hmod]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ha0, Bool.false_or]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_comm (b * 2 ^ k) a,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem u128_shr1_toNat (lo hi : BitVec 64) :
    vkPolyU128 ((lo >>> ((1 : BitVec 64).toNat % 64)) ||| (hi <<< ((63 : BitVec 64).toNat % 64)))
      (hi >>> ((1 : BitVec 64).toNat % 64)) = vkPolyU128 lo hi / 2 := by
  have h1 : (1 : BitVec 64).toNat % 64 = 1 := rfl
  have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
  rw [h1, h63]
  have hlo : (lo >>> (1 : Nat)).toNat = lo.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi : (hi >>> (1 : Nat)).toNat = hi.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh : (hi <<< (63 : Nat)).toNat = (hi.toNat % 2) * 2 ^ 63 := by
    rw [BitVec.toNat_shiftLeft]
    have := hi.isLt
    have hmod : hi.toNat * 2 ^ 63 % 2 ^ 64 = (hi.toNat % 2) * 2 ^ 63 := by omega
    simpa [Nat.shiftLeft_eq] using hmod
  have hor : ((lo >>> (1 : Nat)) ||| (hi <<< (63 : Nat))).toNat =
      (lo >>> (1 : Nat)).toNat + (hi <<< (63 : Nat)).toNat := by
    rw [BitVec.toNat_or, hsh]
    exact nat_or_mul_pow2_eq_add 63 _ _ (by omega)
  unfold vkPolyU128; rw [hor, hlo, hhi, hsh]; have := lo.isLt; have := hi.isLt; omega

private theorem u128_shl1_bit_toNat (lo hi nb : BitVec 64) (hnb : nb.toNat ≤ 1) :
    ((hi >>> ((63 : BitVec 64).toNat % 64)).toNat) * 2 ^ 128 +
      vkPolyU128 ((lo <<< ((1 : BitVec 64).toNat % 64)) ||| nb)
        ((hi <<< ((1 : BitVec 64).toNat % 64)) ||| (lo >>> ((63 : BitVec 64).toNat % 64))) =
      2 * vkPolyU128 lo hi + nb.toNat := by
  have h1 : (1 : BitVec 64).toNat % 64 = 1 := rfl
  have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
  rw [h1, h63]
  have hloS : (lo <<< (1 : Nat)).toNat = (lo.toNat % 2 ^ 63) * 2 := by
    rw [BitVec.toNat_shiftLeft]; have := lo.isLt; simp [Nat.shiftLeft_eq]; omega
  have hhiS : (hi <<< (1 : Nat)).toNat = (hi.toNat % 2 ^ 63) * 2 := by
    rw [BitVec.toNat_shiftLeft]; have := hi.isLt; simp [Nat.shiftLeft_eq]; omega
  have hloT : (lo >>> (63 : Nat)).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhiT : (hi >>> (63 : Nat)).toNat = hi.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hLoOr : ((lo <<< (1 : Nat)) ||| nb).toNat = (lo <<< (1 : Nat)).toNat + nb.toNat := by
    rw [BitVec.toNat_or, Nat.or_comm, hloS]
    have h := nat_or_mul_pow2_eq_add 1 nb.toNat (lo.toNat % 2 ^ 63) (by omega)
    simpa [Nat.add_comm, Nat.pow_one] using h
  have hHiOr : ((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat =
      (hi <<< (1 : Nat)).toNat + (lo >>> (63 : Nat)).toNat := by
    rw [BitVec.toNat_or, Nat.or_comm, hhiS]
    have h := nat_or_mul_pow2_eq_add 1 (lo >>> (63 : Nat)).toNat (hi.toNat % 2 ^ 63)
      (by have := lo.isLt; omega)
    simpa [Nat.add_comm, Nat.pow_one] using h
  unfold vkPolyU128; rw [hLoOr, hHiOr, hloS, hhiS, hloT, hhiT]
  have := lo.isLt; have := hi.isLt; omega

private theorem u128_shl1_toNat {lo hi : BitVec 64} (hlt : vkPolyU128 lo hi < 2 ^ 127) :
    vkPolyU128 (lo <<< ((1 : BitVec 64).toNat % 64))
      ((hi <<< ((1 : BitVec 64).toNat % 64)) ||| (lo >>> ((63 : BitVec 64).toNat % 64))) =
      2 * vkPolyU128 lo hi := by
  have h := u128_shl1_bit_toNat lo hi 0#64 (by show (0#64 : BitVec 64).toNat ≤ 1; decide)
  have hTop : (hi >>> ((63 : BitVec 64).toNat % 64)).toNat = 0 := by
    have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
    rw [h63, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold vkPolyU128 at hlt
    have hhi : hi.toNat < 2 ^ 63 := by omega
    exact Nat.div_eq_of_lt hhi
  rw [hTop, BitVec.or_zero] at h
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
  exact h

private theorem u128_sub_carry_toNat {rlo rhi dlo dhi : BitVec 64} {rcy : Nat}
    (hcy : rcy ≤ 1)
    (hge : vkPolyU128 dlo dhi ≤ rcy * 2 ^ 128 + vkPolyU128 rlo rhi)
    (hlt : rcy * 2 ^ 128 + vkPolyU128 rlo rhi - vkPolyU128 dlo dhi < 2 ^ 128) :
    let brw : BitVec 64 := if rlo < dlo then 1#64 else 0#64
    vkPolyU128 (rlo - dlo) (rhi - dhi - brw) =
      rcy * 2 ^ 128 + vkPolyU128 rlo rhi - vkPolyU128 dlo dhi := by
  dsimp only [vkPolyU128] at hge hlt ⊢
  have h1 := rlo.isLt; have h2 := rhi.isLt; have h3 := dlo.isLt; have h4 := dhi.isLt
  by_cases hltL : rlo < dlo
  · have hltN : rlo.toNat < dlo.toNat := BitVec.lt_def.mp hltL
    simp only [hltL, ↓reduceIte]
    have hsubLo : (rlo - dlo).toNat = 2 ^ 64 + rlo.toNat - dlo.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hsubHi : (rhi - dhi - 1#64).toNat = rcy * 2 ^ 64 + rhi.toNat - dhi.toNat - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub]
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1n]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcy with rfl | rfl <;> omega
    rw [hsubLo, hsubHi]; omega
  · have hgeN : dlo.toNat ≤ rlo.toNat := by have := mt BitVec.lt_def.mpr hltL; omega
    simp only [hltL, ↓reduceIte, BitVec.sub_zero]
    have hsubLo : (rlo - dlo).toNat = rlo.toNat - dlo.toNat := vkPoly_bv64_sub_toNat hgeN
    have hsubHi : (rhi - dhi).toNat = rcy * 2 ^ 64 + rhi.toNat - dhi.toNat := by
      rw [BitVec.toNat_sub]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcy with rfl | rfl <;> omega
    rw [hsubLo, hsubHi]; omega

private theorem u128_and1_eq0_even (lo hi : BitVec 64)
    (h : (lo &&& 1#64) = 0#64) : vkPolyU128 lo hi % 2 = 0 := by
  have h1 : (lo &&& 1#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h1
  unfold vkPolyU128; omega

private theorem u128_and1_ne0_odd (lo hi : BitVec 64)
    (h : (lo &&& 1#64) ≠ 0#64) : vkPolyU128 lo hi % 2 = 1 := by
  have h1 : (lo &&& 1#64).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h1
  unfold vkPolyU128; omega

private theorem u128_or_and1_eq0_even (alo ahi blo bhi : BitVec 64)
    (h : ((alo ||| blo) &&& 1#64) = 0#64) :
    vkPolyU128 alo ahi % 2 = 0 ∧ vkPolyU128 blo bhi % 2 = 0 := by
  have h1 : ((alo ||| blo) &&& 1#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and, BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.and_one_is_mod] at h1
  have h0 : Nat.testBit (alo.toNat ||| blo.toNat) 0 = false := by
    rw [Nat.testBit_zero]; simp [h1]
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_zero, Nat.testBit_zero] at h0
  have ha1 : alo.toNat % 2 ≠ 1 := of_decide_eq_false h0.1
  have hb1 : blo.toNat % 2 ≠ 1 := of_decide_eq_false h0.2
  unfold vkPolyU128; omega

private theorem u128_or_and1_ne0_odd (alo ahi blo bhi : BitVec 64)
    (h : ((alo ||| blo) &&& 1#64) ≠ 0#64) :
    vkPolyU128 alo ahi % 2 = 1 ∨ vkPolyU128 blo bhi % 2 = 1 := by
  have h1 : ((alo ||| blo) &&& 1#64).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_and, BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.and_one_is_mod] at h1
  have h0 : Nat.testBit (alo.toNat ||| blo.toNat) 0 = true := by
    rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_zero, Nat.testBit_zero] at h0
  unfold vkPolyU128
  rcases h0 with ha | hb
  · left; have := of_decide_eq_true ha; omega
  · right; have := of_decide_eq_true hb; omega

private theorem nat_gcd_div2_both {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    Nat.gcd (a / 2) (b / 2) * 2 = Nat.gcd a b := by
  have h1 : a = 2 * (a / 2) := by omega
  have h2 : b = 2 * (b / 2) := by omega
  have hEq : Nat.gcd a b = Nat.gcd (2 * (a / 2)) (2 * (b / 2)) := by rw [← h1, ← h2]
  rw [hEq, Nat.gcd_mul_left, Nat.mul_comm]

private theorem nat_gcd_div2_of_odd {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 1) :
    Nat.gcd (a / 2) b = Nat.gcd a b := by
  have hcop : Nat.Coprime 2 b := by
    unfold Nat.Coprime; rw [Nat.gcd_rec, hb]; decide
  have h1 : a = 2 * (a / 2) := by omega
  have hEq : Nat.gcd a b = Nat.gcd (2 * (a / 2)) b := by rw [← h1]
  rw [hEq, Nat.gcd_comm (a / 2) b, Nat.gcd_comm (2 * (a / 2)) b]
  exact (hcop.gcd_mul_left_cancel_right (a / 2)).symm

private theorem u1_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem u1_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem u1_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem u1_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem u1_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem u1_and_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.and i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem u1_or_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.or i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem u1_shl_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a <<< (b.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem u1_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem u1_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem u1_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m := ⟨hb, h⟩

private theorem u1_store_pair {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {outLoPtr outHiPtr glo ghi : BitVec 64} {R : Mem 64 → Prop}
    (hm : (VkPolyWordsBuf outLoPtr 1 ⋆ VkPolyWordsBuf outHiPtr 1 ⋆ R) m)
    (hQ : ∀ (m' : Mem 64),
      (array64 outLoPtr [glo] ⋆ array64 outHiPtr [ghi] ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var glo) (Arg.var outLoPtr)
        (Expr.store (t := i64) (Arg.var ghi) (Arg.var outHiPtr)
          (Expr.ret (Arg.imm 0#64, ())))) m := by
  have hm' : (VkPolyWordsBuf outLoPtr 1 ⋆ (VkPolyWordsBuf outHiPtr 1 ⋆ R)) m := by fperm hm
  obtain ⟨mL, mHR, hu1, hd1, ⟨wsL, hLL, hAL⟩, hmHR⟩ := sep_iff.mp hm'
  obtain ⟨mH, mR, hu2, hd2, ⟨wsH, hLH, hAH⟩, hR⟩ := sep_iff.mp hmHR
  rcases wsL with _ | ⟨w0, _ | _⟩
  · simp at hLL
  · rcases wsH with _ | ⟨w1, _ | _⟩
    · simp at hLH
    · have hm1 : (array64 outLoPtr [w0] ⋆ (array64 outHiPtr [w1] ⋆ R)) m :=
        sep_iff.mpr ⟨mL, mHR, hu1, hd1, hAL, sep_iff.mpr ⟨mH, mR, hu2, hd2, hAH, hR⟩⟩
      have ⟨hs1, hm2⟩ := vkPoly_stBase glo (by simp) hm1
      apply vkPoly_wp_store64 hs1
      have hm2' : (array64 outHiPtr [w1] ⋆ (array64 outLoPtr [glo] ⋆ R))
          (storeMem m i64 outLoPtr glo) := by fperm hm2
      have ⟨hs2, hm3⟩ := vkPoly_stBase ghi (by simp) hm2'
      apply vkPoly_wp_store64 hs2
      exact hQ _ (by fperm hm3)
    · simp at hLH
  · simp at hLL

private theorem u1_mul_stride (base idx : BitVec 64) (s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

/-! ## 2. `26a`: `brep_vk_gcd_u128_wp` (Exact `Nat.gcd`) -/

public theorem brep_vk_gcd_u128_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec) :
    ∀ xs m Q X, brepVkGcdU128Spec xs m Q X →
      Func.wp Γ brep_vk_gcd_u128.body xs m Q X := by
  dsimp only [brep_vk_gcd_u128]
  rintro ⟨alo0, ahi0, blo0, bhi0, outLoPtr, outHiPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  let g0 := Nat.gcd (vkPolyU128 alo0 ahi0) (vkPolyU128 blo0 bhi0)
  have hA0Lt : vkPolyU128 alo0 ahi0 < 2 ^ 128 := by
    unfold vkPolyU128; have := alo0.isLt; have := ahi0.isLt; omega
  have hB0Lt : vkPolyU128 blo0 bhi0 < 2 ^ 128 := by
    unfold vkPolyU128; have := blo0.isLt; have := bhi0.isLt; omega
  have hRet : ∀ glo ghi, vkPolyU128 glo ghi = g0 →
      wp Γ Q X (Expr.store (t := i64) (Arg.var glo) (Arg.var outLoPtr)
        (Expr.store (t := i64) (Arg.var ghi) (Arg.var outHiPtr)
          (Expr.ret (Arg.imm 0#64, ())))) m :=
    fun glo ghi hg => u1_store_pair hm0 (fun m' hm' => hQ glo ghi m' hg hm')
  have hRetZ : ∀ glo, vkPolyU128 glo 0#64 = g0 →
      wp Γ Q X (Expr.store (t := i64) (Arg.var glo) (Arg.var outLoPtr)
        (Expr.store (t := i64) (Arg.imm 0#64) (Arg.var outHiPtr)
          (Expr.ret (Arg.imm 0#64, ())))) m :=
    fun glo hg => u1_store_pair hm0 (fun m' hm' => hQ glo 0#64 m' hg hm')
  dsimp only [Func.wp, brep_vk_gcd_u128_body]
  -- `if (alo == 0 && ahi == 0)`
  intro Ja0 ⟨hJa0, _⟩
  suffices hA0 : 0 < vkPolyU128 alo0 ahi0 → Ja0.1 () m by
    apply u1_cmp_jnz
    · intro hAloZ; apply u1_cmp_jnz
      · intro hAhiZ
        exact hRet blo0 bhi0 (by
          have h1 := vkPoly_eq_true hAloZ; have h2 := vkPoly_eq_true hAhiZ
          simp [g0, vkPolyU128, h1, h2])
      · intro hAhiNz; exact hA0 (by
          have hne := vkPoly_eq_false hAhiNz
          have : ahi0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          unfold vkPolyU128; omega)
    · intro hAloNz; exact hA0 (by
        have hne := vkPoly_eq_false hAloNz
        have : alo0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        unfold vkPolyU128; omega)
  intro hAPos; apply hJa0; clear hJa0; dsimp only
  -- `if (blo == 0 && bhi == 0)`
  intro Jb0 ⟨hJb0, _⟩
  suffices hB0 : 0 < vkPolyU128 blo0 bhi0 → Jb0.1 () m by
    apply u1_cmp_jnz
    · intro hBloZ; apply u1_cmp_jnz
      · intro hBhiZ
        exact hRet alo0 ahi0 (by
          have h1 := vkPoly_eq_true hBloZ; have h2 := vkPoly_eq_true hBhiZ
          simp [g0, vkPolyU128, h1, h2])
      · intro hBhiNz; exact hB0 (by
          have hne := vkPoly_eq_false hBhiNz
          have : bhi0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          unfold vkPolyU128; omega)
    · intro hBloNz; exact hB0 (by
        have hne := vkPoly_eq_false hBloNz
        have : blo0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        unfold vkPolyU128; omega)
  intro hBPos; apply hJb0; clear hJb0; dsimp only
  -- Fast path: `if (ahi == 0 && bhi == 0)`
  intro Jf ⟨hJf, _⟩
  suffices hFast : Jf.1 () m by
    apply u1_cmp_jnz
    · intro hAhiZ; apply u1_cmp_jnz
      · intro hBhiZ
        apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
        refine hRetZ _ ?_
        have h1 := vkPoly_eq_true hAhiZ; have h2 := vkPoly_eq_true hBhiZ
        have hLe : Nat.gcd alo0.toNat blo0.toNat ≤ alo0.toNat :=
          Nat.gcd_le_left blo0.toNat (by unfold vkPolyU128 at hAPos; simp [h1] at hAPos; omega)
        have hLt64 : Nat.gcd alo0.toNat blo0.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLe alo0.isLt
        simp [g0, vkPolyU128, vkPolyGcdNat, h1, h2, vkPoly_bv64_ofNat_toNat hLt64]
      · intro _; exact hFast
    · intro _; exact hFast
  apply hJf; clear hJf; dsimp only
  -- Loop 1: `while (((alo | blo) & 1) == 0)`
  floop_inv (inv := fun (alo, ahi, blo, bhi, sh, ()) ml =>
      m = ml ∧ 0 < vkPolyU128 alo ahi ∧ 0 < vkPolyU128 blo bhi ∧
      vkPolyU128 alo ahi * 2 ^ sh.toNat < 2 ^ 128 ∧
      vkPolyU128 blo bhi * 2 ^ sh.toNat < 2 ^ 128 ∧
      Nat.gcd (vkPolyU128 alo ahi) (vkPolyU128 blo bhi) * 2 ^ sh.toNat = g0)
    (μ := fun (alo, ahi, _, _, _, ()) => vkPolyU128 alo ahi)
  · fjump
    exact ⟨rfl, hAPos, hBPos, by simpa using hA0Lt, by simpa using hB0Lt, by simp [g0]⟩
  rename_i ih1 hA1Pos hB1Pos hA1Sh hB1Sh hGcd1
  apply u1_or_vv; apply u1_and_vi
  apply u1_cmp_jnz
  · intro hBothEv
    have ⟨hAEv, hBEv⟩ := u128_or_and1_eq0_even alo ahi blo bhi (vkPoly_eq_true hBothEv)
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hA' := u128_shr1_toNat alo ahi
    have hB' := u128_shr1_toNat blo bhi
    have hShLt : sh.toNat < 128 := by
      by_cases h128 : sh.toNat < 128
      · exact h128
      · have hPow : 2 ^ 128 ≤ 2 ^ sh.toNat := Nat.pow_le_pow_right (by decide) (by omega)
        have hGe : 1 * 2 ^ 128 ≤ vkPolyU128 alo ahi * 2 ^ sh.toNat :=
          Nat.mul_le_mul hA1Pos hPow
        omega
    have hShInc : (sh + 1).toNat = sh.toNat + 1 := vkPoly_bv64_add1_toNat (by omega)
    have hPow2 : 2 ^ (sh.toNat + 1) = 2 * 2 ^ sh.toNat := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ih1 _ m (by dsimp only; rw [hA']; omega) ⟨rfl, by rw [hA']; omega, by rw [hB']; omega,
      ?_, ?_, ?_⟩
    · rw [hA', hShInc, hPow2, ← Nat.mul_assoc]; have : vkPolyU128 alo ahi / 2 * 2 =
        vkPolyU128 alo ahi := by omega
      rw [this]; exact hA1Sh
    · rw [hB', hShInc, hPow2, ← Nat.mul_assoc]; have : vkPolyU128 blo bhi / 2 * 2 =
        vkPolyU128 blo bhi := by omega
      rw [this]; exact hB1Sh
    · rw [hA', hB', hShInc, hPow2, ← Nat.mul_assoc, nat_gcd_div2_both hAEv hBEv]; exact hGcd1
  intro hcNotBothEv
  have hAtLeastOneOdd := u128_or_and1_ne0_odd alo ahi blo bhi (vkPoly_eq_false hcNotBothEv)
  -- Loop 2: `while ((alo & 1) == 0)`
  floop_inv (inv := fun (alo2, ahi2, ()) ml =>
      m = ml ∧ 0 < vkPolyU128 alo2 ahi2 ∧
      (vkPolyU128 alo2 ahi2 % 2 = 1 ∨ vkPolyU128 blo bhi % 2 = 1) ∧
      vkPolyU128 alo2 ahi2 * 2 ^ sh.toNat < 2 ^ 128 ∧
      Nat.gcd (vkPolyU128 alo2 ahi2) (vkPolyU128 blo bhi) * 2 ^ sh.toNat = g0)
    (μ := fun (alo2, ahi2, ()) => vkPolyU128 alo2 ahi2)
  · fjump; exact ⟨rfl, hA1Pos, hAtLeastOneOdd, hA1Sh, hGcd1⟩
  rename_i ih2 hA2Pos hOdd2 hA2Sh hGcd2
  apply u1_and_vi; apply u1_cmp_jnz
  · intro hAEv2
    have hEv := u128_and1_eq0_even alo2 ahi2 (vkPoly_eq_true hAEv2)
    have hBOdd : vkPolyU128 blo bhi % 2 = 1 := by
      rcases hOdd2 with h | h
      · omega
      · exact h
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hA' := u128_shr1_toNat alo2 ahi2
    refine ih2 _ m (by dsimp only; rw [hA']; omega) ⟨rfl, by rw [hA']; omega, Or.inr hBOdd, ?_, ?_⟩
    · rw [hA']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_le_self _ 2)) hA2Sh
    · rw [hA', nat_gcd_div2_of_odd hEv hBOdd]; exact hGcd2
  intro hcAOdd2
  have hAOdd2 := u128_and1_ne0_odd alo2 ahi2 (vkPoly_eq_false hcAOdd2)
  -- Loop 3: `while (blo != 0 || bhi != 0)`
  floop_inv (inv := fun (aL, aH, bL, bH, ()) ml =>
      m = ml ∧ 0 < vkPolyU128 aL aH ∧ vkPolyU128 aL aH % 2 = 1 ∧
      vkPolyU128 aL aH * 2 ^ sh.toNat < 2 ^ 128 ∧
      vkPolyU128 bL bH * 2 ^ sh.toNat < 2 ^ 128 ∧
      Nat.gcd (vkPolyU128 aL aH) (vkPolyU128 bL bH) * 2 ^ sh.toNat = g0)
    (μ := fun (aL, aH, bL, bH, ()) => vkPolyU128 aL aH + vkPolyU128 bL bH)
  · fjump; exact ⟨rfl, hA2Pos, hAOdd2, hA2Sh, hB1Sh, hGcd2⟩
  rename_i ih3 hA3Pos hA3Odd hA3Sh hB3Sh hGcd3
  intro Jbd3 ⟨hJbd3, _⟩
  suffices hBody3 : 0 < vkPolyU128 bL bH → Jbd3.1 () m by
    apply u1_cmp_jnz
    · intro hBLNz; exact hBody3 (by
        have hne := vkPoly_ne_true hBLNz
        have : bL.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        unfold vkPolyU128; omega)
    intro hBLZ
    apply u1_cmp_jnz
    · intro hBHNz; exact hBody3 (by
        have hne := vkPoly_ne_true hBHNz
        have : bH.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        unfold vkPolyU128; omega)
    intro hBHZ
    have hBZ : vkPolyU128 bL bH = 0 := by
      have h1 : bL = 0#64 := vkPoly_ne_false hBLZ
      have h2 : bH = 0#64 := vkPoly_ne_false hBHZ
      simp [vkPolyU128, h1, h2]
    have hAFin : vkPolyU128 aL aH * 2 ^ sh.toNat = g0 := by
      simpa [hBZ, Nat.gcd_zero_right] using hGcd3
    -- Loop 4: `while (shift > 0)`
    floop_inv (inv := fun (rL, rH, s4, ()) ml =>
        m = ml ∧ vkPolyU128 rL rH * 2 ^ s4.toNat = g0 ∧
        vkPolyU128 rL rH * 2 ^ s4.toNat < 2 ^ 128)
      (μ := fun (_, _, s4, ()) => s4.toNat)
    · fjump; exact ⟨rfl, hAFin, hA3Sh⟩
    rename_i ih4 hGcd4 hR4Lt
    apply u1_cmp_jnz
    · intro hcS4Pos
      have hS4Pos : 0 < s4.toNat := by have := vkPoly_ugt_true hcS4Pos; simpa using this
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have hSub : (s4 - 1).toNat = s4.toNat - 1 :=
        vkPoly_bv64_sub_toNat (by show 1 ≤ s4.toNat; omega)
      have hPow : 2 ^ s4.toNat = 2 * 2 ^ (s4.toNat - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      have hRLt127 : vkPolyU128 rL rH < 2 ^ 127 := by
        have h2p : 2 ≤ 2 ^ s4.toNat := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hS4Pos; simpa using this
        have hMul : vkPolyU128 rL rH * 2 ≤ vkPolyU128 rL rH * 2 ^ s4.toNat :=
          Nat.mul_le_mul_left _ h2p
        omega
      have hShl := u128_shl1_toNat hRLt127
      refine ih4 _ m (by dsimp only; rw [hSub]; omega) ⟨rfl, ?_, ?_⟩
      · rw [hShl, hSub, Nat.mul_comm 2, Nat.mul_assoc, ← hPow]; exact hGcd4
      · rw [hShl, hSub, Nat.mul_comm 2, Nat.mul_assoc, ← hPow]; exact hR4Lt
    intro hcS4Z; dsimp only at hcS4Z
    have hS4Z : s4.toNat = 0 := by
      have := vkPoly_ugt_false hcS4Z; have : (0 : BitVec 64).toNat = 0 := rfl; omega
    exact hRet rL rH (by simpa [hS4Z] using hGcd4)
  intro hB3Pos; apply hJbd3; clear hJbd3; dsimp only
  -- Inner loop 3a: `while ((blo & 1) == 0)`
  floop_inv (inv := fun (bL2, bH2, ()) ml =>
      m = ml ∧ 0 < vkPolyU128 bL2 bH2 ∧ vkPolyU128 bL2 bH2 ≤ vkPolyU128 bL bH ∧
      Nat.gcd (vkPolyU128 aL aH) (vkPolyU128 bL2 bH2) * 2 ^ sh.toNat = g0)
    (μ := fun (bL2, bH2, ()) => vkPolyU128 bL2 bH2)
  · fjump; exact ⟨rfl, hB3Pos, Nat.le_refl _, hGcd3⟩
  rename_i ih3a hB3aPos hB3aLe hGcd3a
  apply u1_and_vi; apply u1_cmp_jnz
  · intro hBEv3
    have hEv := u128_and1_eq0_even bL2 bH2 (vkPoly_eq_true hBEv3)
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hB' := u128_shr1_toNat bL2 bH2
    refine ih3a _ m (by dsimp only; rw [hB']; omega)
      ⟨rfl, by rw [hB']; omega, by rw [hB']; omega, ?_⟩
    rw [hB', Nat.gcd_comm, nat_gcd_div2_of_odd hEv hA3Odd, Nat.gcd_comm]; exact hGcd3a
  intro hcBOdd3
  have hBOdd3 := u128_and1_ne0_odd bL2 bH2 (vkPoly_eq_false hcBOdd3)
  have hB3aSh : vkPolyU128 bL2 bH2 * 2 ^ sh.toNat < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hB3aLe) hB3Sh
  -- Optional swap if `a > b`
  intro Jsw ⟨hJsw, _⟩
  suffices hSw : ∀ aL' aH' bL' bH' : BitVec 64,
      0 < vkPolyU128 aL' aH' → vkPolyU128 aL' aH' % 2 = 1 →
      vkPolyU128 aL' aH' ≤ vkPolyU128 bL' bH' →
      vkPolyU128 aL' aH' * 2 ^ sh.toNat < 2 ^ 128 →
      vkPolyU128 bL' bH' * 2 ^ sh.toNat < 2 ^ 128 →
      vkPolyU128 aL' aH' + vkPolyU128 bL' bH' = vkPolyU128 aL aH + vkPolyU128 bL2 bH2 →
      Nat.gcd (vkPolyU128 aL' aH') (vkPolyU128 bL' bH') * 2 ^ sh.toNat = g0 →
      Jsw.1 (aL', aH', bL', bH', ()) m by
    apply u1_cmp_vv_jnz
    · intro hHiGt
      have hGt : bH2.toNat < aH.toNat := vkPoly_ugt_true hHiGt
      exact hSw bL2 bH2 aL aH hB3aPos hBOdd3
        (by unfold vkPolyU128; have := aL.isLt; have := bL2.isLt; omega)
        hB3aSh hA3Sh (Nat.add_comm _ _) (by rw [Nat.gcd_comm]; exact hGcd3a)
    intro hHiLe; dsimp only at hHiLe
    have hHiLeN : aH.toNat ≤ bH2.toNat := by have := vkPoly_ugt_false hHiLe; omega
    apply u1_cmp_vv_jnz
    · intro hHiEq
      have hEqN : aH.toNat = bH2.toNat := congrArg BitVec.toNat (vkPoly_eq_true hHiEq)
      apply u1_cmp_vv_jnz
      · intro hLoGt
        have hGt : bL2.toNat < aL.toNat := vkPoly_ugt_true hLoGt
        exact hSw bL2 bH2 aL aH hB3aPos hBOdd3 (by unfold vkPolyU128; omega)
          hB3aSh hA3Sh (Nat.add_comm _ _) (by rw [Nat.gcd_comm]; exact hGcd3a)
      · intro hLoLe; dsimp only at hLoLe
        have hLeN : aL.toNat ≤ bL2.toNat := by have := vkPoly_ugt_false hLoLe; omega
        exact hSw aL aH bL2 bH2 hA3Pos hA3Odd (by unfold vkPolyU128; omega)
          hA3Sh hB3aSh rfl hGcd3a
    · intro hHiNe
      have hNeN : aH.toNat ≠ bH2.toNat := fun h => vkPoly_eq_false hHiNe (BitVec.eq_of_toNat_eq h)
      exact hSw aL aH bL2 bH2 hA3Pos hA3Odd
        (by unfold vkPolyU128; have := aL.isLt; have := bL2.isLt; omega)
        hA3Sh hB3aSh rfl hGcd3a
  intro aL' aH' bL' bH' hA'Pos hA'Odd hA'LeB' hA'Sh hB'Sh hSumEq hGcdSw
  apply hJsw; clear hJsw; dsimp only
  -- Borrow & subtract `b' = b' - a'`
  intro Jbrw ⟨hJbrw, _⟩
  suffices hBrw : Jbrw.1 (if bL' < aL' then 1#64 else 0#64, ()) m by
    apply u1_cmp_vv_jnz
    · intro hLt
      have hLtB : bL' < aL' := BitVec.lt_def.mpr (vkPoly_ult_true hLt)
      simpa [hLtB] using hBrw
    · intro hGe
      have hNotLt : ¬ bL' < aL' := fun h => by
        have := vkPoly_ult_false hGe; have := BitVec.lt_def.mp h; omega
      simpa [hNotLt] using hBrw
  apply hJbrw; clear hJbrw; dsimp only
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  have hB'Lt128 : vkPolyU128 bL' bH' < 2 ^ 128 := by
    unfold vkPolyU128; have := bL'.isLt; have := bH'.isLt; omega
  have hSub := u128_sub_carry_toNat (rlo := bL') (rhi := bH') (dlo := aL') (dhi := aH') (rcy := 0)
    (by decide) (by simpa using hA'LeB') (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at hSub
  refine ih3 _ m (by dsimp only; rw [hSub]; omega) ⟨rfl, hA'Pos, hA'Odd, hA'Sh, ?_, ?_⟩
  · rw [hSub]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hB'Sh
  · rw [hSub, Nat.gcd_sub_self_right hA'LeB']; exact hGcdSw

#assert_std3 brep_vk_gcd_u128_wp

/-! ## 3. `26b`: `brep_vk_div_u128_bounded_wp` (Exact 128-bit Division) -/

private theorem u128_div_step_nb (n : Nat) {nlo nhi : BitVec 64} {b : Nat}
    (hb : 1 ≤ b) (hbLe : b ≤ 128)
    (hInv : vkPolyU128 nlo nhi = n % 2 ^ b * 2 ^ (128 - b)) :
    (nhi >>> ((63 : BitVec 64).toNat % 64)).toNat = (n / 2 ^ (b - 1)) % 2 ∧
    vkPolyU128 (nlo <<< ((1 : BitVec 64).toNat % 64))
      ((nhi <<< ((1 : BitVec 64).toNat % 64)) ||| (nlo >>> ((63 : BitVec 64).toNat % 64))) =
      n % 2 ^ (b - 1) * 2 ^ (128 - (b - 1)) := by
  have hPowB : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have hPow127 : 2 ^ 127 = 2 ^ (b - 1) * 2 ^ (128 - b) := by
    have hk : (b - 1) + (128 - b) = 127 := by omega
    rw [← hk, Nat.pow_add]
  have hModSplit : n % 2 ^ b = (n / 2 ^ (b - 1) % 2) * 2 ^ (b - 1) + n % 2 ^ (b - 1) := by
    rw [hPowB, Nat.mul_comm 2, Nat.mod_mul, Nat.add_comm, Nat.mul_comm (2 ^ (b - 1))]
  have hTop : (nhi >>> ((63 : BitVec 64).toNat % 64)).toNat = vkPolyU128 nlo nhi / 2 ^ 127 := by
    have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
    rw [h63, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold vkPolyU128; have := nlo.isLt; have := nhi.isLt; omega
  have hNbEq : (nhi >>> ((63 : BitVec 64).toNat % 64)).toNat = n / 2 ^ (b - 1) % 2 := by
    rw [hTop, hInv, hModSplit, Nat.add_mul, Nat.mul_assoc, ← hPow127]
    have hRemLt : n % 2 ^ (b - 1) * 2 ^ (128 - b) < 2 ^ 127 := by
      rw [hPow127]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
        (Nat.pow_pos (by decide : 0 < 2))
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hRemLt, Nat.zero_add]
  refine ⟨hNbEq, ?_⟩
  have hSh := u128_shl1_bit_toNat nlo nhi 0#64 (by show (0#64 : BitVec 64).toNat ≤ 1; decide)
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.or_zero, h0n, Nat.add_zero, hNbEq, hInv, hModSplit, Nat.add_mul, Nat.mul_assoc,
    ← hPow127] at hSh
  have hPowNext : 2 * 2 ^ (128 - b) = 2 ^ (128 - (b - 1)) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have h2_127 : 2 * 2 ^ 127 = 2 ^ 128 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hRHS : 2 * (n / 2 ^ (b - 1) % 2 * 2 ^ 127 + n % 2 ^ (b - 1) * 2 ^ (128 - b)) =
      n / 2 ^ (b - 1) % 2 * 2 ^ 128 + n % 2 ^ (b - 1) * 2 ^ (128 - (b - 1)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (n / 2 ^ (b - 1) % 2),
      Nat.mul_assoc, h2_127, ← Nat.mul_assoc, Nat.mul_comm 2 (n % 2 ^ (b - 1)),
      Nat.mul_assoc, hPowNext]
  rw [hRHS] at hSh
  omega

public theorem brep_vk_div_u128_bounded_wp (Γ : Env) :
    ∀ xs m Q X, brepVkDivU128BoundedSpec xs m Q X →
      Func.wp Γ brep_vk_div_u128_bounded.body xs m Q X := by
  dsimp only [brep_vk_div_u128_bounded]
  rintro ⟨nlo0, nhi0, dlo0, dhi0, maxQ, ⟨⟩⟩ m Q X hQ
  dsimp only [brepVkDivU128BoundedSpec] at hQ
  let n0 := vkPolyU128 nlo0 nhi0
  let d0 := vkPolyU128 dlo0 dhi0
  have hn0Lt : n0 < 2 ^ 128 := by unfold n0 vkPolyU128; have := nlo0.isLt; have := nhi0.isLt; omega
  have hd0Lt : d0 < 2 ^ 128 := by unfold d0 vkPolyU128; have := dlo0.isLt; have := dhi0.isLt; omega
  dsimp only [Func.wp, brep_vk_div_u128_bounded_body]
  -- `if (dlo == 0 && dhi == 0) return 0xFF..F;`
  intro Jd0 ⟨hJd0, _⟩
  suffices hDnz : 0 < d0 → (dlo0 ≠ 0#64 ∨ dhi0 ≠ 0#64) → Jd0.1 () m by
    apply u1_cmp_jnz
    · intro hDloZ; apply u1_cmp_jnz
      · intro hDhiZ
        have hdZ : d0 = 0 := by
          have h1 := vkPoly_eq_true hDloZ; have h2 := vkPoly_eq_true hDhiZ
          simp [d0, vkPolyU128, h1, h2]
        simpa [n0, d0, hdZ] using hQ
      · intro hDhiNz
        have hne := vkPoly_eq_false hDhiNz
        have : dhi0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        exact hDnz (by unfold d0 vkPolyU128; omega) (Or.inr hne)
    · intro hDloNz
      have hne := vkPoly_eq_false hDloNz
      have : dlo0.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
      exact hDnz (by unfold d0 vkPolyU128; omega) (Or.inl hne)
  intro hDPos hDnz; apply hJd0; clear hJd0; dsimp only
  -- Fast 64-bit path: `if (nhi == 0 && dhi == 0)`
  intro Jf ⟨hJf, _⟩
  suffices hMain : Jf.1 () m by
    apply u1_cmp_jnz
    · intro hNhiZ; apply u1_cmp_jnz
      · intro hDhiZ
        have h1 := vkPoly_eq_true hNhiZ; have h2 := vkPoly_eq_true hDhiZ
        have hDloNz : dlo0 ≠ 0#64 := by
          rcases hDnz with h | h
          · exact h
          · exact absurd h2 h
        have hDivEq : (nlo0 / dlo0).toNat = n0 / d0 := by
          rw [BitVec.toNat_udiv]; simp [n0, d0, vkPolyU128, h1, h2]
        apply u1_udiv_vv hDloNz; dsimp only
        apply u1_cmp_vv_jnz
        · intro hcGt
          have hGt : n0 / d0 > maxQ.toNat := by have := vkPoly_ugt_true hcGt; omega
          have hCond : d0 = 0 ∨ n0 / d0 > maxQ.toNat := Or.inr hGt
          simpa [n0, d0, hCond] using hQ
        · intro hcLe
          have hLe : n0 / d0 ≤ maxQ.toNat := by have := vkPoly_ugt_false hcLe; omega
          have hCond : ¬(d0 = 0 ∨ n0 / d0 > maxQ.toNat) := by omega
          have hEq : nlo0 / dlo0 = BitVec.ofNat 64 (n0 / d0) := by
            apply BitVec.eq_of_toNat_eq
            rw [hDivEq, vkPoly_bv64_ofNat_toNat (by omega)]
          dsimp only [wp, vals, Arg.val]; rw [hEq]
          simpa [n0, d0, hCond] using hQ
      · intro _; exact hMain
    · intro _; exact hMain
  apply hJf; clear hJf; dsimp only
  -- 128-iteration exact restoring binary long division loop
  floop_inv (inv := fun (nlo, nhi, rlo, rhi, qlo, qhi, bit, ()) ml =>
      m = ml ∧ bit.toNat ≤ 128 ∧ vkPolyU128 rlo rhi < d0 ∧
      vkPolyU128 qlo qhi * d0 + vkPolyU128 rlo rhi = n0 / 2 ^ bit.toNat ∧
      vkPolyU128 nlo nhi = n0 % 2 ^ bit.toNat * 2 ^ (128 - bit.toNat))
    (μ := fun (_, _, _, _, _, _, bit, ()) => bit.toNat)
  · fjump
    refine ⟨rfl, by decide, hDPos, ?_, ?_⟩
    · have hDiv0 : n0 / 2 ^ 128 = 0 := Nat.div_eq_of_lt hn0Lt
      simp [vkPolyU128, hDiv0]
    · have hMod : n0 % 2 ^ 128 = n0 := Nat.mod_eq_of_lt hn0Lt
      simp [n0, hMod]
  rename_i ihB hBitLe hRLtD hDivInv hNInv
  apply u1_cmp_jnz
  · intro hcBitPos
    have hBitPos : 0 < bit.toNat := by have := vkPoly_ugt_true hcBitPos; simpa using this
    have hBitSub : (bit - 1).toNat = bit.toNat - 1 :=
      vkPoly_bv64_sub_toNat (by show 1 ≤ bit.toNat; omega)
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hNbEq, hNNext⟩ := u128_div_step_nb n0 hBitPos hBitLe hNInv
    have hNbLe1 : (nhi >>> ((63 : BitVec 64).toNat % 64)).toNat ≤ 1 := by omega
    have hRShift := u128_shl1_bit_toNat rlo rhi (nhi >>> ((63 : BitVec 64).toNat % 64)) hNbLe1
    have hRcyLe1 : (rhi >>> ((63 : BitVec 64).toNat % 64)).toNat ≤ 1 := by
      have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
      rw [h63, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := rhi.isLt; omega
    have hQLt127 : vkPolyU128 qlo qhi < 2 ^ 127 := by
      have hDivLt : n0 / 2 ^ bit.toNat < 2 ^ 127 := by
        have hPow : 2 ≤ 2 ^ bit.toNat := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hBitPos; simpa using this
        have hLe := Nat.div_le_div_left hPow (by decide : 0 < 2) (a := n0)
        omega
      have hQLe : vkPolyU128 qlo qhi ≤ vkPolyU128 qlo qhi * d0 :=
        Nat.le_mul_of_pos_right _ hDPos
      omega
    have hQShift := u128_shl1_toNat hQLt127
    have hQShift1 := u128_shl1_bit_toNat qlo qhi 1 (by show (1 : BitVec 64).toNat ≤ 1; decide)
    have hQTop0 : (qhi >>> ((63 : BitVec 64).toNat % 64)).toNat = 0 := by
      have h63 : (63 : BitVec 64).toNat % 64 = 63 := rfl
      rw [h63, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      unfold vkPolyU128 at hQLt127; omega
    rw [hQTop0] at hQShift1; simp only [Nat.zero_mul, Nat.zero_add] at hQShift1
    have hDivStep : 2 * (n0 / 2 ^ bit.toNat) + n0 / 2 ^ (bit.toNat - 1) % 2 =
        n0 / 2 ^ (bit.toNat - 1) := by
      have hPow : 2 ^ bit.toNat = 2 ^ (bit.toNat - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [hPow, ← Nat.div_div_eq_div_mul]; omega
    let nb := nhi >>> ((63 : BitVec 64).toNat % 64)
    let rcy := rhi >>> ((63 : BitVec 64).toNat % 64)
    let rhi1 := (rhi <<< ((1 : BitVec 64).toNat % 64)) ||| (rlo >>> ((63 : BitVec 64).toNat % 64))
    let rlo1 := (rlo <<< ((1 : BitVec 64).toNat % 64)) ||| nb
    let qhi1 := (qhi <<< ((1 : BitVec 64).toNat % 64)) ||| (qlo >>> ((63 : BitVec 64).toNat % 64))
    let qlo1 := qlo <<< ((1 : BitVec 64).toNat % 64)
    have hR1Val : rcy.toNat * 2 ^ 128 + vkPolyU128 rlo1 rhi1 =
        2 * vkPolyU128 rlo rhi + n0 / 2 ^ (bit.toNat - 1) % 2 := by
      rw [← hNbEq]; exact hRShift
    have hR1Lt2d : rcy.toNat * 2 ^ 128 + vkPolyU128 rlo1 rhi1 < 2 * d0 := by omega
    intro Jstep ⟨hJstep, _⟩
    have hCont : ∀ rL rH qL, vkPolyU128 rL rH < d0 →
        vkPolyU128 qL qhi1 * d0 + vkPolyU128 rL rH = n0 / 2 ^ (bit.toNat - 1) →
        Jstep.1 (rL, rH, qL, ()) m := fun rL rH qL hRL hDI =>
      hJstep _ m (ihB _ m (by dsimp only [vals, Arg.val]; rw [hBitSub]; omega)
        ⟨rfl, by dsimp only [vals, Arg.val]; rw [hBitSub]; omega, hRL,
         by dsimp only [vals, Arg.val]; rw [hBitSub]; exact hDI,
         by dsimp only [vals, Arg.val]; rw [hBitSub]; exact hNNext⟩)
    intro Jsub ⟨hJsub, _⟩
    have hDoSub : d0 ≤ rcy.toNat * 2 ^ 128 + vkPolyU128 rlo1 rhi1 → Jsub.1 () m := fun hGeD =>
      hJsub () m (by
        intro Jbrw ⟨hJbrw, _⟩
        suffices hBrw : Jbrw.1 (if rlo1 < dlo0 then 1#64 else 0#64, ()) m by
          apply u1_cmp_vv_jnz
          · intro hLt
            have hLtB : rlo1 < dlo0 := BitVec.lt_def.mpr (vkPoly_ult_true hLt)
            simpa [hLtB] using hBrw
          · intro hGe
            have hNotLt : ¬ rlo1 < dlo0 := fun h => by
              have hGeN : dlo0.toNat ≤ rlo1.toNat := by
                have := vkPoly_ult_false hGe; dsimp only [rlo1, nb] at *; omega
              have hLtN : rlo1.toNat < dlo0.toNat := BitVec.lt_def.mp h; omega
            simpa [hNotLt] using hBrw
        apply hJbrw; clear hJbrw; dsimp only
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have hSub := u128_sub_carry_toNat (rlo := rlo1) (rhi := rhi1) (dlo := dlo0) (dhi := dhi0)
          (rcy := rcy.toNat) hRcyLe1 hGeD (by omega)
        refine hCont _ _ _ (by rw [hSub]; omega) ?_
        dsimp only [qhi1]
        rw [hSub, hQShift1, show (1 : BitVec 64).toNat = 1 from rfl, Nat.add_mul, Nat.one_mul,
          Nat.mul_assoc]
        have hEq2 : 2 * (vkPolyU128 qlo qhi * d0) + d0 +
            (rcy.toNat * 2 ^ 128 + vkPolyU128 rlo1 rhi1 - d0) =
            2 * (vkPolyU128 qlo qhi * d0 + vkPolyU128 rlo rhi) + n0 / 2 ^ (bit.toNat - 1) % 2 := by
          omega
        rw [hEq2, hDivInv, hDivStep])
    have hNoSub : rcy.toNat * 2 ^ 128 + vkPolyU128 rlo1 rhi1 < d0 →
        Jstep.1 (rlo1, rhi1, qlo1, ()) m := fun hLtD => by
      have hRcy0 : rcy.toNat = 0 := by
        by_cases h0 : rcy.toNat = 0; · exact h0
        · have : 2 ^ 128 ≤ rcy.toNat * 2 ^ 128 := by omega
          omega
      refine hCont rlo1 rhi1 qlo1 (by omega) ?_
      rw [hQShift, Nat.mul_assoc]
      have hEq2 : 2 * (vkPolyU128 qlo qhi * d0) + vkPolyU128 rlo1 rhi1 =
          2 * (vkPolyU128 qlo qhi * d0 + vkPolyU128 rlo rhi) + n0 / 2 ^ (bit.toNat - 1) % 2 := by
        omega
      rw [hEq2, hDivInv, hDivStep]
    constructor
    · intro hcRcyNz
      have hNz : rcy.toNat ≠ 0 := fun h => vkPoly_ne_true hcRcyNz (BitVec.eq_of_toNat_eq h)
      exact hDoSub (by omega)
    intro hcRcyZ
    have hRcyZ : rcy.toNat = 0 := congrArg BitVec.toNat (vkPoly_ne_false hcRcyZ)
    constructor
    · intro hcHiGt
      have hGt : dhi0.toNat < rhi1.toNat := vkPoly_ugt_true hcHiGt
      exact hDoSub (by unfold d0 vkPolyU128; have := rlo1.isLt; have := dlo0.isLt; omega)
    intro hcHiLe
    have hHiLe : rhi1.toNat ≤ dhi0.toNat := by
      have := vkPoly_ugt_false hcHiLe; dsimp only [rhi1] at *; omega
    constructor
    · intro hcHiEq
      have hEq : rhi1.toNat = dhi0.toNat := congrArg BitVec.toNat (vkPoly_eq_true hcHiEq)
      constructor
      · intro hcLoGe
        have hGe : dlo0.toNat ≤ rlo1.toNat := vkPoly_uge_true hcLoGe
        exact hDoSub (by unfold d0 vkPolyU128; omega)
      · intro hcLoLt
        have hLt : rlo1.toNat < dlo0.toNat := by
          have := vkPoly_uge_false hcLoLt; dsimp only [rlo1, nb] at *; omega
        exact hNoSub (by unfold d0 vkPolyU128; omega)
    · intro hcHiNe
      have hNe : rhi1.toNat ≠ dhi0.toNat := fun h =>
        vkPoly_eq_false hcHiNe (BitVec.eq_of_toNat_eq h)
      exact hNoSub (by unfold d0 vkPolyU128; have := rlo1.isLt; have := dlo0.isLt; omega)
  -- Loop finished (`bit = 0`): exact quotient `vkPolyU128 qlo qhi = n0 / d0`!
  intro hcBitZ; dsimp only at hcBitZ
  have hBitZ : bit.toNat = 0 := by
    have := vkPoly_ugt_false hcBitZ; have : (0 : BitVec 64).toNat = 0 := rfl; omega
  have hQEqDiv : vkPolyU128 qlo qhi = n0 / d0 := by
    have hEq : vkPolyU128 qlo qhi * d0 + vkPolyU128 rlo rhi = n0 := by
      simpa [hBitZ] using hDivInv
    have hLe : vkPolyU128 qlo qhi * d0 ≤ n0 := by rw [← hEq]; exact Nat.le_add_right _ _
    have hLt : n0 < (vkPolyU128 qlo qhi + 1) * d0 := by
      rw [← hEq, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hRLtD _
    exact (Nat.div_eq_of_lt_le hLe hLt).symm
  apply u1_cmp_jnz
  · intro hcQhiNz
    have hNz : qhi.toNat ≠ 0 := fun h => vkPoly_ne_true hcQhiNz (BitVec.eq_of_toNat_eq h)
    have hGt : n0 / d0 > maxQ.toNat := by
      have := maxQ.isLt; unfold vkPolyU128 at hQEqDiv; omega
    have hCond : d0 = 0 ∨ n0 / d0 > maxQ.toNat := Or.inr hGt
    simpa [n0, d0, hCond] using hQ
  intro hcQhiZ
  have hQhiZ : qhi.toNat = 0 := congrArg BitVec.toNat (vkPoly_ne_false hcQhiZ)
  have hQloEq : qlo.toNat = n0 / d0 := by unfold vkPolyU128 at hQEqDiv; omega
  apply u1_cmp_vv_jnz
  · intro hcGt; dsimp only at hcGt
    have hGt : n0 / d0 > maxQ.toNat := by have := vkPoly_ugt_true hcGt; omega
    have hCond : d0 = 0 ∨ n0 / d0 > maxQ.toNat := Or.inr hGt
    simpa [n0, d0, hCond] using hQ
  intro hcLe; dsimp only [wp, vals, Arg.val] at hcLe ⊢
  have hLe : n0 / d0 ≤ maxQ.toNat := by have := vkPoly_ugt_false hcLe; omega
  have hCond : ¬(d0 = 0 ∨ n0 / d0 > maxQ.toNat) := by omega
  have hEq : qlo = BitVec.ofNat 64 (n0 / d0) := by
    apply BitVec.eq_of_toNat_eq; rw [hQloEq, vkPoly_bv64_ofNat_toNat (by omega)]
  rw [hEq]; simpa [n0, d0, hCond] using hQ

#assert_std3 brep_vk_div_u128_bounded_wp

/-! ## 4. `26c`: `brep_vk_decode_pbt_hom4_wp` (Exact Total Completeness) -/

private theorem u1_out4_split2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf p 4 ⋆ R) m) :
    (VkPolyWordsBuf p 1 ⋆ VkPolyWordsBuf (p + 8#64) 1 ⋆
      VkPolyWordsBuf (p + 16#64) 2 ⋆ R) m := by
  obtain ⟨mO, mR, hu, hd, ⟨ws, hL, hA⟩, hR⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hL
  simp only [array64_cons, array64_nil, sep_emp] at hA
  have h8 : p + 8 = p + 8#64 := rfl
  have h16 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h8] at hA
  obtain ⟨m0, m123, hu0, hd0, hc0, h123⟩ := sep_iff.mp hA
  obtain ⟨m1, m23, hu1, hd1, hc1, h23⟩ := sep_iff.mp h123
  have b0 : VkPolyWordsBuf p 1 m0 :=
    ⟨[w0], rfl, by simp [array64_cons, array64_nil, sep_emp]; exact hc0⟩
  have b1 : VkPolyWordsBuf (p + 8#64) 1 m1 :=
    ⟨[w1], rfl, by simp [array64_cons, array64_nil, sep_emp]; exact hc1⟩
  have b23 : VkPolyWordsBuf (p + 16#64) 2 m23 :=
    ⟨[w2, w3], rfl, by simp [array64_cons, array64_nil, sep_emp]; exact h23⟩
  have hAll := sep_iff.mpr ⟨mO, mR, hu, hd,
    sep_iff.mpr ⟨m0, m123, hu0, hd0, b0, sep_iff.mpr ⟨m1, m23, hu1, hd1, b1, b23⟩⟩, hR⟩
  fperm hAll

private theorem u1_out4_merge2 {p glo ghi : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [glo] ⋆ array64 (p + 8#64) [ghi] ⋆ VkPolyWordsBuf (p + 16#64) 2 ⋆ R) m) :
    (VkPolyWordsBuf p 4 ⋆ R) m ∧ loadVal m i64 p = some glo ∧
      loadVal m i64 (p + 8#64) = some ghi := by
  have h0 : (array64 p [glo] ⋆ (array64 (p + 8#64) [ghi] ⋆
      (VkPolyWordsBuf (p + 16#64) 2 ⋆ R))) m := by fperm hm
  have l0 : loadVal m i64 p = some glo := vkPoly_load_arr_base (by simp) h0
  have h1 : (array64 (p + 8#64) [ghi] ⋆ (array64 p [glo] ⋆
      (VkPolyWordsBuf (p + 16#64) 2 ⋆ R))) m := by fperm hm
  have l1 : loadVal m i64 (p + 8#64) = some ghi := vkPoly_load_arr_base (by simp) h1
  obtain ⟨m0, r0, hu0, hd0, ha0, hr0⟩ := sep_iff.mp h0
  obtain ⟨m1, r1, hu1, hd1, ha1, hr1⟩ := sep_iff.mp hr0
  obtain ⟨m23, mR, hu2, hd2, ⟨ws23, hl23, ha23⟩, hR⟩ := sep_iff.mp hr1
  rcases ws23 with _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩ <;> simp at hl23
  simp only [array64_cons, array64_nil, sep_emp] at ha0 ha1 ha23
  have h8 : p + 8 = p + 8#64 := rfl
  have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hRaw : ((cell64 p glo ⋆ cell64 (p + 8#64) ghi ⋆ (cell64 (p + 16#64) w2 ⋆
      cell64 (p + 16#64 + 8) w3)) ⋆ R) m := by
    have hS := sep_iff.mpr ⟨m0, r0, hu0, hd0, ha0,
      sep_iff.mpr ⟨m1, r1, hu1, hd1, ha1, sep_iff.mpr ⟨m23, mR, hu2, hd2, ha23, hR⟩⟩⟩
    fperm hS
  have hArr : (array64 p [glo, ghi, w2, w3] ⋆ R) m := by
    simp only [array64_cons, array64_nil, sep_emp, h8, h16]; fperm hRaw
  exact ⟨sep_mono (fun _ h => ⟨[glo, ghi, w2, w3], rfl, h⟩) hArr, l0, l1⟩

private theorem u1_num_loads {numsPtr i : BitVec 64} {nums : Fin 4 → PbtNumModel} {mStat : Mem 64}
    (fi : Fin 4) (hFi : fi.val = i.toNat) (hRo : VkPolyPbtNum4ModelRoAt numsPtr nums mStat) :
    let n := nums fi
    n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧
    loadVal mStat i64 (numsPtr + i * 32) = some (BitVec.ofNat 64 n.off) ∧
    loadVal mStat i64 (numsPtr + i * 32 + 8) = some (BitVec.ofNat 64 n.len) ∧
    loadVal mStat i64 (numsPtr + i * 32 + 16) = some (BitVec.ofNat 64 n.neg) := by
  rcases hRo fi with ⟨h1, h2, h3, _, l0, l1, l2, _⟩
  have hB : numsPtr + i * 32 = numsPtr + BitVec.ofNat 64 (32 * fi.val) := by
    rw [hFi]; exact u1_mul_stride ..
  exact ⟨h1, h2, h3, by rw [hB]; exact l0, by rw [hB]; exact l1, by rw [hB]; exact l2⟩

private theorem u1_limb_ld_val {limbsPtr : BitVec 64} {noff : Nat} {limbs : List Nat}
    {A : Mem 64 → Prop} {mStat m : Mem 64} (c : Nat) (cv : BitVec 64) (hcv : cv.toNat = c)
    (hlt : noff + c < limbs.length)
    (hLimRo : VkPolyU64RoArrayAt limbsPtr limbs mStat) (hm : (A ⋆ Eq mStat) m) :
    loadVal m i64 (limbsPtr + (BitVec.ofNat 64 noff + cv) * 8) =
      some (BitVec.ofNat 64 (limbs.getD (noff + c) 0)) := by
  have h58 := hLimRo.1
  have ⟨_, hl⟩ := hLimRo.2 (noff + c) hlt
  have hGet : limbs.getD (noff + c) 0 = limbs[noff + c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hGet]; apply vkPoly_load_eq hm
  rw [u1_mul_stride, vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega),
    vkPoly_bv64_ofNat_toNat (by omega), hcv]
  exact hl

private theorem u1_mask32_toNat (x : Nat) :
    (BitVec.ofNat 64 x &&& 0xFFFFFFFF).toNat = x % 2 ^ 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h2, Nat.mod_mul_right_mod]

private theorem u1_or_shl32_toNat (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< ((32 : BitVec 64).toNat % 64))).toNat = a.toNat + b.toNat * 2 ^ 32 := by
  have h32 : (32 : BitVec 64).toNat % 64 = 32 := rfl
  rw [h32, BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hSh : b.toNat <<< 32 % 2 ^ 64 = b.toNat * 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hSh]; exact nat_or_mul_pow2_eq_add 32 a.toNat b.toNat ha

private theorem u1_pbt_gcd_prefix_step (limbs : List Nat) (nums : Fin 4 → PbtNumModel)
    (i : Nat) (hi : i < 4) :
    let mVal := fun j : Fin 4 => vkPolyPbtNumU128 limbs (nums j).off (nums j).len
    let gp := fun k => match k with
      | 0 => 0 | 1 => mVal 0 | 2 => Nat.gcd (mVal 0) (mVal 1)
      | 3 => Nat.gcd (Nat.gcd (mVal 0) (mVal 1)) (mVal 2) | _ => vkPolyPbtHom4Gcd limbs nums
    Nat.gcd (gp i) (mVal ⟨i, hi⟩) = gp (i + 1) := by
  intro mVal gp
  rcases i with _ | _ | _ | _ | k
  · simp [gp, mVal, Nat.gcd_zero_left]
  · simp [gp, mVal]
  · simp [gp, mVal]
  · simp [gp, mVal, vkPolyPbtHom4Gcd]
  · omega

private theorem u1_or_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    have h0 : a.toNat ||| b.toNat = 0 := by
      have := congrArg BitVec.toNat h; simpa [BitVec.toNat_or] using this
    have hA : a.toNat = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [hk.1, Nat.zero_testBit]
    have hB : b.toNat = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [hk.2, Nat.zero_testBit]
    exact ⟨BitVec.eq_of_toNat_eq hA, BitVec.eq_of_toNat_eq hB⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem u1_wp_dec_limb0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {limbsPtr : BitVec 64} {limbs : List Nat} {noff nlen : Nat}
    {P : Mem 64 → Prop} {mStat ml : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hLimRo : VkPolyU64RoArrayAt limbsPtr limbs mStat) (hm : (P ⋆ Eq mStat) ml)
    (hLen64 : nlen < 2 ^ 64) (hFit : noff + nlen ≤ limbs.length)
    (hK : ∀ lo1 : BitVec 64,
      lo1.toNat = (if 1 ≤ nlen then limbs.getD noff 0 % 2 ^ 32 else 0) →
      wp Γ Q X (k (lo1, ())) ml) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons (ts := [i64]) k Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64)
          (Arg.var (BitVec.ofNat 64 nlen), Arg.imm 1, ())) fun c =>
      Expr.jnz (Arg.var c.fst)
        (Expr.let_ (Op.mk (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 noff), Arg.imm 8, ())) fun o =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var limbsPtr, Arg.var o.fst, ())) fun p =>
         Expr.load i64 (Arg.var p.fst) fun v =>
         Expr.let_ (Op.mk (OpCode.and i64) (Arg.var v, Arg.imm 0xFFFFFFFF, ())) fun mv =>
         Expr.jump Js.fst (Arg.var mv.fst, ()))
        (Expr.jump Js.fst (Arg.imm 0, ()))) ml := by
  have hLim58 := hLimRo.1
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  intro J1 ⟨hJ1, _⟩
  apply u1_cmp_jnz
  · intro hc1
    have hGe1 : 1 ≤ nlen := by
      have := vkPoly_uge_true hc1; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    have hl0 := u1_limb_ld_val (noff := noff) 0 0#64 rfl (by omega) hLimRo hm
    simp only [BitVec.add_zero, Nat.add_zero] at hl0
    apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 hl0; apply u1_and_vi
    exact hJ1 _ ml (hK _ (by dsimp only [Arg.val]; rw [u1_mask32_toNat]; simp [hGe1]))
  · intro hc0
    have hLt1 : ¬(1 ≤ nlen) := by
      have := vkPoly_uge_false hc0; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    exact hJ1 _ ml (hK 0#64 (by simp [hLt1]))

private theorem u1_wp_dec_limb1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {limbsPtr lo1 : BitVec 64} {limbs : List Nat} {noff nlen : Nat}
    {P : Mem 64 → Prop} {mStat ml : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hLimRo : VkPolyU64RoArrayAt limbsPtr limbs mStat) (hm : (P ⋆ Eq mStat) ml)
    (hLen64 : nlen < 2 ^ 64) (hFit : noff + nlen ≤ limbs.length)
    (hLo1 : lo1.toNat = (if 1 ≤ nlen then limbs.getD noff 0 % 2 ^ 32 else 0))
    (hK : ∀ lo2 : BitVec 64,
      lo2.toNat = (if 1 ≤ nlen then limbs.getD noff 0 % 2 ^ 32 else 0) +
        (if 2 ≤ nlen then limbs.getD (noff + 1) 0 % 2 ^ 32 * 2 ^ 32 else 0) →
      wp Γ Q X (k (lo2, ())) ml) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons (ts := [i64]) k Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64)
          (Arg.var (BitVec.ofNat 64 nlen), Arg.imm 2, ())) fun c =>
      Expr.jnz (Arg.var c.fst)
        (Expr.let_ (Op.mk (OpCode.add i64)
            (Arg.var (BitVec.ofNat 64 noff), Arg.imm 1, ())) fun i1 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var limbsPtr, Arg.var o.fst, ())) fun p =>
         Expr.load i64 (Arg.var p.fst) fun v =>
         Expr.let_ (Op.mk (OpCode.and i64) (Arg.var v, Arg.imm 0xFFFFFFFF, ())) fun mv =>
         Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var mv.fst, Arg.imm 32, ())) fun sh =>
         Expr.let_ (Op.mk (OpCode.or i64) (Arg.var lo1, Arg.var sh.fst, ())) fun r =>
         Expr.jump Js.fst (Arg.var r.fst, ()))
        (Expr.jump Js.fst (Arg.var lo1, ()))) ml := by
  have hLim58 := hLimRo.1
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  intro J2 ⟨hJ2, _⟩
  apply u1_cmp_jnz
  · intro hc2
    have hGe2 : 2 ≤ nlen := by
      have := vkPoly_uge_true hc2; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    have hl1 := u1_limb_ld_val (noff := noff) 1 1 rfl (by omega) hLimRo hm
    apply u1_add_vi; apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 hl1
    apply u1_and_vi; apply u1_shl_vi; apply u1_or_vv
    refine hJ2 _ ml (hK _ ?_)
    have hL1Lt : lo1.toNat < 2 ^ 32 := by
      rw [hLo1]; split
      · exact Nat.mod_lt _ (by decide)
      · decide
    have hM1Lt : (BitVec.ofNat 64 (limbs.getD (noff + 1) 0) &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
      rw [u1_mask32_toNat]; exact Nat.mod_lt _ (by decide)
    dsimp only [Arg.val]
    rw [u1_or_shl32_toNat _ _ hL1Lt hM1Lt, hLo1, u1_mask32_toNat]; simp [hGe2]
  · intro hc1
    have hLt2 : ¬(2 ≤ nlen) := by
      have := vkPoly_uge_false hc1; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    exact hJ2 _ ml (hK lo1 (by simp [hLt2, hLo1]))

private theorem u1_wp_dec_limb2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {limbsPtr : BitVec 64} {limbs : List Nat} {noff nlen : Nat}
    {P : Mem 64 → Prop} {mStat ml : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hLimRo : VkPolyU64RoArrayAt limbsPtr limbs mStat) (hm : (P ⋆ Eq mStat) ml)
    (hLen64 : nlen < 2 ^ 64) (hFit : noff + nlen ≤ limbs.length)
    (hK : ∀ hi1 : BitVec 64,
      hi1.toNat = (if 3 ≤ nlen then limbs.getD (noff + 2) 0 % 2 ^ 32 else 0) →
      wp Γ Q X (k (hi1, ())) ml) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons (ts := [i64]) k Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64)
          (Arg.var (BitVec.ofNat 64 nlen), Arg.imm 3, ())) fun c =>
      Expr.jnz (Arg.var c.fst)
        (Expr.let_ (Op.mk (OpCode.add i64)
            (Arg.var (BitVec.ofNat 64 noff), Arg.imm 2, ())) fun i2 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var limbsPtr, Arg.var o.fst, ())) fun p =>
         Expr.load i64 (Arg.var p.fst) fun v =>
         Expr.let_ (Op.mk (OpCode.and i64) (Arg.var v, Arg.imm 0xFFFFFFFF, ())) fun mv =>
         Expr.jump Js.fst (Arg.var mv.fst, ()))
        (Expr.jump Js.fst (Arg.imm 0, ()))) ml := by
  have hLim58 := hLimRo.1
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  intro J3 ⟨hJ3, _⟩
  apply u1_cmp_jnz
  · intro hc3
    have hGe3 : 3 ≤ nlen := by
      have := vkPoly_uge_true hc3; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    have hl2 := u1_limb_ld_val (noff := noff) 2 2 rfl (by omega) hLimRo hm
    apply u1_add_vi; apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 hl2; apply u1_and_vi
    exact hJ3 _ ml (hK _ (by dsimp only [Arg.val]; rw [u1_mask32_toNat]; simp [hGe3]))
  · intro hc2
    have hLt3 : ¬(3 ≤ nlen) := by
      have := vkPoly_uge_false hc2; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    exact hJ3 _ ml (hK 0#64 (by simp [hLt3]))

private theorem u1_wp_dec_limb3 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {limbsPtr lo2 hi1 : BitVec 64} {limbs : List Nat} {noff nlen : Nat}
    {P : Mem 64 → Prop} {mStat ml : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hLimRo : VkPolyU64RoArrayAt limbsPtr limbs mStat) (hm : (P ⋆ Eq mStat) ml)
    (hLen64 : nlen < 2 ^ 64) (hFit : noff + nlen ≤ limbs.length)
    (hLo2 : lo2.toNat = (if 1 ≤ nlen then limbs.getD noff 0 % 2 ^ 32 else 0) +
      (if 2 ≤ nlen then limbs.getD (noff + 1) 0 % 2 ^ 32 * 2 ^ 32 else 0))
    (hHi1 : hi1.toNat = (if 3 ≤ nlen then limbs.getD (noff + 2) 0 % 2 ^ 32 else 0))
    (hK : ∀ hi2 : BitVec 64, vkPolyU128 lo2 hi2 = vkPolyPbtNumU128 limbs noff nlen →
      wp Γ Q X (k (hi2, ())) ml) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons (ts := [i64]) k Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64)
          (Arg.var (BitVec.ofNat 64 nlen), Arg.imm 4, ())) fun c =>
      Expr.jnz (Arg.var c.fst)
        (Expr.let_ (Op.mk (OpCode.add i64)
            (Arg.var (BitVec.ofNat 64 noff), Arg.imm 3, ())) fun i3 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i3.fst, Arg.imm 8, ())) fun o =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var limbsPtr, Arg.var o.fst, ())) fun p =>
         Expr.load i64 (Arg.var p.fst) fun v =>
         Expr.let_ (Op.mk (OpCode.and i64) (Arg.var v, Arg.imm 0xFFFFFFFF, ())) fun mv =>
         Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var mv.fst, Arg.imm 32, ())) fun sh =>
         Expr.let_ (Op.mk (OpCode.or i64) (Arg.var hi1, Arg.var sh.fst, ())) fun r =>
         Expr.jump Js.fst (Arg.var r.fst, ()))
        (Expr.jump Js.fst (Arg.var hi1, ()))) ml := by
  have hLim58 := hLimRo.1
  have h4N : (4 : BitVec 64).toNat = 4 := rfl
  intro J4 ⟨hJ4, _⟩
  apply u1_cmp_jnz
  · intro hc4
    have hEq4 : nlen = 4 := by
      have := congrArg BitVec.toNat (vkPoly_eq_true hc4)
      rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    have hl3 := u1_limb_ld_val (noff := noff) 3 3 rfl (by omega) hLimRo hm
    apply u1_add_vi; apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 hl3
    apply u1_and_vi; apply u1_shl_vi; apply u1_or_vv
    refine hJ4 _ ml (hK _ ?_)
    have hH1Lt : hi1.toNat < 2 ^ 32 := by
      rw [hHi1]; split
      · exact Nat.mod_lt _ (by decide)
      · decide
    have hM3Lt : (BitVec.ofNat 64 (limbs.getD (noff + 3) 0) &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
      rw [u1_mask32_toNat]; exact Nat.mod_lt _ (by decide)
    dsimp only [Arg.val]; unfold vkPolyU128 vkPolyPbtNumU128
    rw [u1_or_shl32_toNat _ _ hH1Lt hM3Lt, hLo2, hHi1, u1_mask32_toNat]
    simp only [hEq4, show 1 ≤ 4 by decide, show 2 ≤ 4 by decide, show 3 ≤ 4 by decide,
      ↓reduceIte]; omega
  · intro hcNe4
    have hNe4 : nlen ≠ 4 := fun h =>
      vkPoly_eq_false hcNe4 (BitVec.eq_of_toNat_eq (by rw [vkPoly_bv64_ofNat_toNat hLen64, h]; rfl))
    refine hJ4 _ ml (hK hi1 ?_)
    unfold vkPolyU128 vkPolyPbtNumU128
    rw [hLo2, hHi1]; simp only [hNe4, ↓reduceIte]
    by_cases h3 : 3 ≤ nlen <;> simp only [h3, ↓reduceIte] <;> omega

private theorem u1_wp_st4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {J : Cont []}
    {outPtr i2 sv : BitVec 64} {ws2 : List (BitVec 64)} {R : Mem 64 → Prop} {ml2 : Mem 64}
    (hi2Lt : i2.toNat < 4) (hWL2 : ws2.length = 4) (hmArr2 : (array64 outPtr ws2 ⋆ R) ml2)
    (hStepSt : ∀ (idx : Nat), idx < 4 → idx = i2.toNat →
      J () (storeMem ml2 i64 (outPtr + BitVec.ofNat 64 (8 * idx)) sv)) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64) (Arg.var i2, Arg.imm 0, ())) fun c0 =>
       Expr.jnz (Arg.var c0.fst)
         (Expr.store (t := i64) (Arg.var sv) (Arg.var outPtr) (Expr.jump J ()))
         (Expr.group (fun _ => Blocks.cons (ts := []) (fun _ => Expr.jump J ()) Blocks.nil)
            fun Js1 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64) (Arg.var i2, Arg.imm 1, ())) fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 8, ())) fun a1 =>
             Expr.store (t := i64) (Arg.var sv) (Arg.var a1.fst) (Expr.jump Js1.fst ()))
            (Expr.group (fun _ => Blocks.cons (ts := []) (fun _ => Expr.jump Js1.fst ()) Blocks.nil)
                fun Js2 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64) (Arg.var i2, Arg.imm 2, ())) fun c2 =>
             Expr.jnz (Arg.var c2.fst)
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 16, ())) fun a2 =>
                Expr.store (t := i64) (Arg.var sv) (Arg.var a2.fst) (Expr.jump Js2.fst ()))
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 24, ())) fun a3 =>
                Expr.store (t := i64) (Arg.var sv) (Arg.var a3.fst) (Expr.jump Js2.fst ())))))
      ml2 := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  apply u1_cmp_jnz
  · intro hc0
    have h0 : 0 = i2.toNat := (congrArg BitVec.toNat (vkPoly_eq_true hc0)).symm
    have ⟨hs0, _⟩ := vkPoly_stBase sv (by omega) hmArr2
    apply vkPoly_wp_store64 hs0; simpa using hStepSt 0 (by decide) h0
  intro hcNe0; intro Jst1 ⟨hJst1, _⟩
  have hStep1 : ∀ idx, idx < 4 → idx = i2.toNat →
      Jst1.1 () (storeMem ml2 i64 (outPtr + BitVec.ofNat 64 (8 * idx)) sv) :=
    fun idx hIdx hEq => hJst1 () _ (hStepSt idx hIdx hEq)
  apply u1_cmp_jnz
  · intro hc1
    have h1 : 1 = i2.toNat := by have := congrArg BitVec.toNat (vkPoly_eq_true hc1); omega
    apply u1_add_vi
    have ⟨hs1, _⟩ := vkPoly_stIdx 1 sv (by omega) hmArr2
    apply vkPoly_wp_store64 hs1; exact hStep1 1 (by decide) h1
  intro hcNe1; intro Jst2 ⟨hJst2, _⟩
  have hStep2 : ∀ idx, idx < 4 → idx = i2.toNat →
      Jst2.1 () (storeMem ml2 i64 (outPtr + BitVec.ofNat 64 (8 * idx)) sv) :=
    fun idx hIdx hEq => hJst2 () _ (hStep1 idx hIdx hEq)
  apply u1_cmp_jnz
  · intro hc2
    have h2 : 2 = i2.toNat := by have := congrArg BitVec.toNat (vkPoly_eq_true hc2); omega
    apply u1_add_vi
    have ⟨hs2, _⟩ := vkPoly_stIdx 2 sv (by omega) hmArr2
    apply vkPoly_wp_store64 hs2; exact hStep2 2 (by decide) h2
  intro hcNe2
  have h3 : 3 = i2.toNat := by
    have hn0 : i2.toNat ≠ 0 := fun h => vkPoly_eq_false hcNe0 (BitVec.eq_of_toNat_eq h)
    have hn1 : i2.toNat ≠ 1 := fun h => vkPoly_eq_false hcNe1 (BitVec.eq_of_toNat_eq (by omega))
    have hn2 : i2.toNat ≠ 2 := fun h => vkPoly_eq_false hcNe2 (BitVec.eq_of_toNat_eq (by omega))
    omega
  apply u1_add_vi
  have ⟨hs3, _⟩ := vkPoly_stIdx 3 sv (by omega) hmArr2
  apply vkPoly_wp_store64 hs3; exact hStep2 3 (by decide) h3

public theorem brep_vk_decode_pbt_hom4_wp (Γ : Env)
    (hGcd128 : Γ.Has "brep_vk_gcd_u128" brepVkGcdU128Spec)
    (hDiv128 : Γ.Has "brep_vk_div_u128_bounded" brepVkDivU128BoundedSpec) :
    ∀ xs m Q X, brepVkDecodePbtHom4Spec xs m Q X →
      Func.wp Γ brep_vk_decode_pbt_hom4.body xs m Q X := by
  dsimp only [brep_vk_decode_pbt_hom4]
  rintro ⟨limbsPtr, llenBv, numsPtr, outPtr, modeBv, ⟨⟩⟩ m Q X
    ⟨limbs, nums, R, hLen, hm0, hRoR, hQ⟩
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h4N : (4 : BitVec 64).toNat = 4 := rfl
  obtain ⟨mO, mStat, hu0, hd0, hmO0, hRStat⟩ := sep_iff.mp hm0
  have ⟨hLimRo, hNum4Ro⟩ := hRoR mStat hRStat
  have hmSt0 : (VkPolyWordsBuf outPtr 4 ⋆ Eq mStat) m :=
    sep_iff.mpr ⟨mO, mStat, hu0, hd0, hmO0, rfl⟩
  let mVal := fun i : Fin 4 => vkPolyPbtNumU128 limbs (nums i).off (nums i).len
  let gcdPrefix (k : Nat) : Nat := match k with
    | 0 => 0 | 1 => mVal 0 | 2 => Nat.gcd (mVal 0) (mVal 1)
    | 3 => Nat.gcd (Nat.gcd (mVal 0) (mVal 1)) (mVal 2) | _ => vkPolyPbtHom4Gcd limbs nums
  have hRetErr : ∀ rc m', (rc = 5#64 ∨ rc = 6#64) →
      ¬(vkPolyPbtHom4Valid limbs nums modeBv.toNat ∧
        vkPolyPbtHom4InBounds limbs nums modeBv.toNat) →
      (VkPolyWordsBuf outPtr 4 ⋆ Eq mStat) m' → Q (rc, ()) m' := fun rc m' hrc hNot hm' =>
    hQ rc m' (Or.inr hrc) (vkPoly_sep_eq_weaken hRStat hm')
      ⟨fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide),
       fun hV => absurd hV hNot⟩
      (fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide))
  dsimp only [Func.wp, brep_vk_decode_pbt_hom4_body]
  floop_inv (inv := fun (glo, ghi, nNz, i, ()) ml =>
      i.toNat ≤ 4 ∧
      (∀ j : Fin 4, j.val < i.toNat →
        (nums j).len ≤ 4 ∧ (nums j).off ≤ limbs.length ∧
        (nums j).len ≤ limbs.length - (nums j).off ∧ (nums j).neg ≤ 1) ∧
      vkPolyU128 glo ghi = gcdPrefix i.toNat ∧
      (modeBv.toNat = 0 → i.toNat = 4 → 0 < mVal 3 ∧ (nums 3).neg = 0) ∧
      (modeBv.toNat ≠ 0 → (nNz = 0#64 ↔ ∀ j : Fin 4, j.val < min i.toNat 3 → mVal j = 0)) ∧
      (VkPolyWordsBuf outPtr 4 ⋆ Eq mStat) ml)
    (μ := fun (_, _, _, i, ()) => 4 - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h), rfl,
      fun _ h => absurd h (by decide),
      fun _ => ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩, hmSt0⟩
  rename_i ml1 ih1 hi1Le hVal1 hGcd1 hW1 hNz1 hm1
  apply u1_cmp_jnz
  · intro hcI1Lt
    have hi1Lt : i.toNat < 4 := by have := vkPoly_ult_true hcI1Lt; simpa using this
    let fi : Fin 4 := ⟨i.toNat, hi1Lt⟩
    have ⟨hOff64, hLen64, hNeg64, lOff, lLen, lNeg⟩ := u1_num_loads fi rfl hNum4Ro
    apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lOff)
    apply u1_mul_vi; apply u1_add_vv; apply u1_add_vi
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lLen)
    apply u1_mul_vi; apply u1_add_vv; apply u1_add_vi
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lNeg)
    apply u1_cmp_jnz
    · intro hcLenGt; exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
        have := vkPoly_ugt_true hcLenGt; rw [vkPoly_bv64_ofNat_toNat hLen64] at this
        have := (h.1.1 fi).1; omega) hm1
    intro hcLenLe4
    have hLenLe4 : (nums fi).len ≤ 4 := by
      have := vkPoly_ugt_false hcLenLe4; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    apply u1_cmp_vv_jnz
    · intro hcOffGt; exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
        have := vkPoly_ugt_true hcOffGt; rw [vkPoly_bv64_ofNat_toNat hOff64, ← hLen] at this
        have := (h.1.1 fi).2.1; omega) hm1
    intro hcOffLe
    have hOffLe : (nums fi).off ≤ limbs.length := by
      have := vkPoly_ugt_false hcOffLe; rw [vkPoly_bv64_ofNat_toNat hOff64, ← hLen] at this; omega
    have hSubN : (llenBv - BitVec.ofNat 64 (nums fi).off).toNat = limbs.length - (nums fi).off := by
      rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hOff64]; omega),
        vkPoly_bv64_ofNat_toNat hOff64, hLen]
    apply u1_sub_vv; apply u1_cmp_vv_jnz
    · intro hcFitGt; exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
        have := vkPoly_ugt_true hcFitGt; rw [vkPoly_bv64_ofNat_toNat hLen64, hSubN] at this
        have := (h.1.1 fi).2.2.1; omega) hm1
    intro hcFit
    have hFit : (nums fi).len ≤ limbs.length - (nums fi).off := by
      have := vkPoly_ugt_false hcFit; rw [vkPoly_bv64_ofNat_toNat hLen64, hSubN] at this; omega
    apply u1_cmp_jnz
    · intro hcNegGt; exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
        have := vkPoly_ugt_true hcNegGt; rw [vkPoly_bv64_ofNat_toNat hNeg64] at this
        have := (h.1.1 fi).2.2.2; omega) hm1
    intro hcNegLe
    have hNegLe : (nums fi).neg ≤ 1 := by
      have := vkPoly_ugt_false hcNegLe; rw [vkPoly_bv64_ofNat_toNat hNeg64] at this; omega
    apply u1_wp_dec_limb0 hLimRo hm1 hLen64 (by omega); intro lo1 hLo1
    apply u1_wp_dec_limb1 hLimRo hm1 hLen64 (by omega) hLo1; intro lo2 hLo2
    apply u1_wp_dec_limb2 hLimRo hm1 hLen64 (by omega); intro hi1 hHi1
    apply u1_wp_dec_limb3 hLimRo hm1 hLen64 (by omega) hLo2 hHi1; intro hi2 hMValEq; dsimp only
    change vkPolyU128 lo2 hi2 = mVal fi at hMValEq
    intro JchkW ⟨hJchkW, _⟩
    suffices hChkW : (modeBv.toNat = 0 → i.toNat = 3 → 0 < mVal 3 ∧ (nums 3).neg = 0) →
        JchkW.1 () ml1 by
      apply u1_cmp_jnz
      · intro hcM0
        have hM0 : modeBv.toNat = 0 := congrArg BitVec.toNat (vkPoly_eq_true hcM0)
        apply u1_cmp_jnz
        · intro hcI3
          have hI3 : i.toNat = 3 := by have := congrArg BitVec.toNat (vkPoly_eq_true hcI3); omega
          have hFi3 : fi = 3 := Fin.ext hI3
          intro Jw ⟨hJw, _⟩
          have hW : 0 < mVal 3 → Jw.1 () ml1 := fun hPos3 => hJw () ml1 (by
            apply u1_cmp_jnz
            · intro hcNegNz
              have hNegNz : (nums 3).neg ≠ 0 := by
                have hne : BitVec.ofNat 64 (nums fi).neg ≠ 0 := vkPoly_ne_true hcNegNz
                rw [hFi3] at hne
                intro hz; exact hne (BitVec.eq_of_toNat_eq
                  (by rw [vkPoly_bv64_ofNat_toNat (hFi3 ▸ hNeg64), hz]; rfl))
              exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => hNegNz (h.1.2.1 hM0).2) hm1
            intro hcNegZ
            have hNeg0 : (nums 3).neg = 0 := by
              have h : (BitVec.ofNat 64 (nums fi).neg).toNat = 0 :=
                congrArg BitVec.toNat (vkPoly_ne_false hcNegZ)
              rw [hFi3, vkPoly_bv64_ofNat_toNat (hFi3 ▸ hNeg64)] at h; exact h
            exact hChkW (fun _ _ => ⟨hPos3, hNeg0⟩))
          apply u1_cmp_jnz
          · intro hcLoZ; apply u1_cmp_jnz
            · intro hcHiZ
              have hZ : mVal 3 = 0 := by
                have h1 := vkPoly_eq_true hcLoZ; have h2 := vkPoly_eq_true hcHiZ
                rw [← hFi3, ← hMValEq]; simp [vkPolyU128, h1, h2]
              exact hRetErr 6#64 ml1 (Or.inr rfl)
                (fun h => by have := (h.1.2.1 hM0).1; dsimp only [mVal] at hZ; omega) hm1
            · intro hcHiNz; exact hW (by
                have hne := vkPoly_eq_false hcHiNz
                have : hi2.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                rw [← hFi3, ← hMValEq]; unfold vkPolyU128; omega)
          · intro hcLoNz; exact hW (by
              have hne := vkPoly_eq_false hcLoNz
              have : lo2.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
              rw [← hFi3, ← hMValEq]; unfold vkPolyU128; omega)
        · intro hcINe3
          have hINe3 : i.toNat ≠ 3 := fun h =>
            vkPoly_eq_false hcINe3 (BitVec.eq_of_toNat_eq (by omega))
          exact hChkW (fun _ h3 => absurd h3 hINe3)
      · intro hcMNz
        have hMNz : modeBv.toNat ≠ 0 := fun h => vkPoly_eq_false hcMNz (BitVec.eq_of_toNat_eq h)
        exact hChkW (fun h0 _ => absurd h0 hMNz)
    intro hWStep; apply hJchkW; clear hJchkW; dsimp only
    intro Jnz ⟨hJnz, _⟩
    suffices hNz : ∀ nz' : BitVec 64,
        (modeBv.toNat ≠ 0 →
          (nz' = 0#64 ↔ ∀ j : Fin 4, j.val < min (i.toNat + 1) 3 → mVal j = 0)) →
        Jnz.1 (nz', ()) ml1 by
      apply u1_cmp_jnz
      · intro hcMNz
        have hMNz : modeBv.toNat ≠ 0 := fun h => vkPoly_ne_true hcMNz (BitVec.eq_of_toNat_eq h)
        apply u1_cmp_jnz
        · intro hcI3
          have hI3 : i.toNat < 3 := by have := vkPoly_ult_true hcI3; omega
          apply u1_or_vv; apply u1_or_vv
          refine hNz _ (fun _ => ?_)
          dsimp only [Arg.val]; rw [u1_or_zero_iff, u1_or_zero_iff, hNz1 hMNz]
          have hM0Iff : (lo2 = 0#64 ∧ hi2 = 0#64) ↔ mVal fi = 0 := by
            rw [← hMValEq]; unfold vkPolyU128
            constructor
            · rintro ⟨rfl, rfl⟩; rfl
            · intro hz
              have h0b : (0#64 : BitVec 64).toNat = 0 := rfl
              exact ⟨BitVec.eq_of_toNat_eq (by rw [h0b]; omega),
                BitVec.eq_of_toNat_eq (by rw [h0b]; omega)⟩
          constructor
          · rintro ⟨⟨hPrev, hLoZ⟩, hHiZ⟩ j hj
            by_cases heq : j.val = i.toNat
            · have : j = fi := Fin.ext heq; subst this; exact hM0Iff.mp ⟨hLoZ, hHiZ⟩
            · exact hPrev j (by omega)
          · intro hAll
            have ⟨hLoZ, hHiZ⟩ := hM0Iff.mpr (hAll fi (by dsimp [fi]; omega))
            exact ⟨⟨fun j hj => hAll j (by omega), hLoZ⟩, hHiZ⟩
        · intro hcIGe3
          have hIGe3 : 3 ≤ i.toNat := by have := vkPoly_ult_false hcIGe3; omega
          refine hNz nNz (fun _ => ?_)
          rw [hNz1 hMNz, show min (i.toNat + 1) 3 = min i.toNat 3 by omega]
      · intro hcM0
        have hM0 : modeBv.toNat = 0 := congrArg BitVec.toNat (vkPoly_ne_false hcM0)
        exact hNz nNz (fun h => absurd hM0 h)
    intro nz' hNz'; apply hJnz; clear hJnz; dsimp only
    apply u1_add_vi
    apply wp_call_of_spec; apply hGcd128; dsimp only [vals, Arg.val]
    refine ⟨VkPolyWordsBuf (outPtr + 16#64) 2 ⋆ Eq mStat, by
      have h := u1_out4_split2 hm1; fperm h, fun glo' ghi' mG hGcdEq hmG => ?_⟩
    have ⟨hmG4, lGlo, lGhi⟩ :=
      u1_out4_merge2 (p := outPtr) (glo := glo') (ghi := ghi') (R := Eq mStat) (m := mG)
        (by fperm hmG)
    apply vkPoly_wp_load64 lGlo; apply u1_add_vi; apply vkPoly_wp_load64 lGhi; apply u1_add_vi
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ih1 (glo', ghi', nz', i + 1, ()) mG (by dsimp only; rw [hInc]; omega)
      ⟨by rw [hInc]; omega, fun j hj => ?_, ?_, fun hM0 h4 => ?_, by rw [hInc]; exact hNz', hmG4⟩
    · rw [hInc] at hj
      by_cases heq : j.val = i.toNat
      · have : j = fi := Fin.ext heq; subst this; exact ⟨hLenLe4, hOffLe, hFit, hNegLe⟩
      · exact hVal1 j (by omega)
    · rw [hInc, hGcdEq, hGcd1, hMValEq]
      exact u1_pbt_gcd_prefix_step limbs nums i.toNat hi1Lt
    · rw [hInc] at h4; exact hWStep hM0 (by omega)
  -- Pass 1 done (`i = 4`): check normal!=0 and gcd>0
  intro hcIGe4; dsimp only at hcIGe4
  have hiEq4 : i.toNat = 4 := by have := vkPoly_ult_false hcIGe4; omega
  have hValAll : ∀ j : Fin 4, (nums j).len ≤ 4 ∧ (nums j).off ≤ limbs.length ∧
      (nums j).len ≤ limbs.length - (nums j).off ∧ (nums j).neg ≤ 1 := fun j => hVal1 j (by omega)
  have hGcdAll : vkPolyU128 glo ghi = vkPolyPbtHom4Gcd limbs nums := by rw [hGcd1, hiEq4]; rfl
  have hWAll : modeBv.toNat = 0 → 0 < mVal 3 ∧ (nums 3).neg = 0 := fun h0 => hW1 h0 hiEq4
  intro Jp2 ⟨hJp2, _⟩
  suffices hPass2 : (modeBv.toNat ≠ 0 → 0 < mVal 0 + mVal 1 + mVal 2) → Jp2.1 () ml1 by
    apply u1_cmp_jnz
    · intro hcMNz
      have hMNz : modeBv.toNat ≠ 0 := fun h => vkPoly_ne_true hcMNz (BitVec.eq_of_toNat_eq h)
      apply u1_cmp_jnz
      · intro hcNzZ; have hAll0 := (hNz1 hMNz).mp (vkPoly_eq_true hcNzZ)
        exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
          have := h.1.2.2 hMNz; have h0 := hAll0 0 (by omega); have h1 := hAll0 1 (by omega)
          have h2 := hAll0 2 (by omega); dsimp only [mVal] at h0 h1 h2; omega) hm1
      · intro hcNzNz; refine hPass2 (fun _ => ?_)
        by_cases hPos : 0 < mVal 0 + mVal 1 + mVal 2; · exact hPos
        exfalso; exact vkPoly_eq_false hcNzNz ((hNz1 hMNz).mpr (fun j hj => by
          rcases j with ⟨_ | _ | _ | _ | _, hjv⟩ <;> simp at hj ⊢ <;> omega))
    · intro hcM0; exact hPass2 (fun h => absurd (congrArg BitVec.toNat (vkPoly_ne_false hcM0)) h)
  intro hNormNz; apply hJp2; clear hJp2; dsimp only
  have hValidAll : vkPolyPbtHom4Valid limbs nums modeBv.toNat := ⟨hValAll, hWAll, hNormNz⟩
  intro Jg2 ⟨hJg2, _⟩
  suffices hGPos : 0 < vkPolyPbtHom4Gcd limbs nums → Jg2.1 () ml1 by
    apply u1_cmp_jnz
    · intro hcGloZ; apply u1_cmp_jnz
      · intro hcGhiZ; exact hRetErr 6#64 ml1 (Or.inr rfl) (fun h => by
          have h1 := vkPoly_eq_true hcGloZ; have h2 := vkPoly_eq_true hcGhiZ
          have hGZ : vkPolyPbtHom4Gcd limbs nums = 0 := by rw [← hGcdAll]; simp [vkPolyU128, h1, h2]
          have := h.2.1; omega) hm1
      · intro hcGhiNz; exact hGPos (by
          have : ghi.toNat ≠ 0 := fun h => vkPoly_eq_false hcGhiNz (BitVec.eq_of_toNat_eq h)
          rw [← hGcdAll]; unfold vkPolyU128; omega)
    · intro hcGloNz; exact hGPos (by
        have : glo.toNat ≠ 0 := fun h => vkPoly_eq_false hcGloNz (BitVec.eq_of_toNat_eq h)
        rw [← hGcdAll]; unfold vkPolyU128; omega)
  intro hGPos; apply hJg2; clear hJg2; dsimp only
  -- Pass 2: divide each component by exact `(glo, ghi)`, check bounds, apply sign, store to `out`
  obtain ⟨mO2, mS2, huO2, hdO2, ⟨ws0, hWL0, hAW0⟩, rfl⟩ := sep_iff.mp hm1
  have hmArr0 : (array64 outPtr ws0 ⋆ Eq mStat) ml1 :=
    sep_iff.mpr ⟨mO2, mStat, huO2, hdO2, hAW0, rfl⟩
  floop_inv (inv := fun (i2, ()) ml2 =>
      i2.toNat ≤ 4 ∧
      (∀ j : Fin 4, j.val < i2.toNat →
        mVal j / vkPolyPbtHom4Gcd limbs nums ≤ vkPolyPbtHom4MaxQ modeBv.toNat j.val) ∧
      (modeBv.toNat = 0 → i2.toNat = 4 → 0 < mVal 3 / vkPolyPbtHom4Gcd limbs nums) ∧
      ∃ ws : List (BitVec 64), ws.length = 4 ∧
        (∀ j : Fin 4, j.val < i2.toNat →
          ws.getD j.val 0#64 = vkPolyPbtHom4Word limbs nums modeBv.toNat j) ∧
        (array64 outPtr ws ⋆ Eq mStat) ml2)
    (μ := fun (i2, ()) => 4 - i2.toNat)
  · fjump
    exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => absurd h (by decide),
      ws0, hWL0, fun _ h => False.elim (Nat.not_lt_zero _ h), hmArr0⟩
  rename_i ml2 ih2 hi2Le hBnd2 hW2Pos ws2 hWL2 hOut2 hmArr2
  have hm2Buf : (VkPolyWordsBuf outPtr 4 ⋆ Eq mStat) ml2 :=
    sep_mono (fun _ h => ⟨ws2, hWL2, h⟩) hmArr2
  apply u1_cmp_jnz
  · intro hcI2Lt; dsimp only at hcI2Lt
    have hi2Lt : i2.toNat < 4 := by have := vkPoly_ult_true hcI2Lt; omega
    let fi : Fin 4 := ⟨i2.toNat, hi2Lt⟩
    have ⟨hOff64, hLen64, hNeg64, lOff, lLen, lNeg⟩ := u1_num_loads fi rfl hNum4Ro
    have ⟨hLenLe4, hOffLe, hFit, hNegLe⟩ := hValAll fi
    have hSubN : (llenBv - BitVec.ofNat 64 (nums fi).off).toNat = limbs.length - (nums fi).off := by
      rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hOff64]; omega),
        vkPoly_bv64_ofNat_toNat hOff64, hLen]
    apply u1_mul_vi; apply u1_add_vv; apply vkPoly_wp_load64 (vkPoly_load_eq hmArr2 lOff)
    apply u1_mul_vi; apply u1_add_vv; apply u1_add_vi
    apply vkPoly_wp_load64 (vkPoly_load_eq hmArr2 lLen)
    apply u1_mul_vi; apply u1_add_vv; apply u1_add_vi
    apply vkPoly_wp_load64 (vkPoly_load_eq hmArr2 lNeg)
    apply u1_cmp_jnz
    · intro hc; have := vkPoly_ugt_true hc; rw [vkPoly_bv64_ofNat_toNat hLen64] at this; omega
    intro _; apply u1_cmp_vv_jnz
    · intro hc; have := vkPoly_ugt_true hc
      rw [vkPoly_bv64_ofNat_toNat hOff64, ← hLen] at this; omega
    intro _; apply u1_sub_vv; apply u1_cmp_vv_jnz
    · intro hc; have := vkPoly_ugt_true hc
      rw [vkPoly_bv64_ofNat_toNat hLen64, hSubN] at this; omega
    intro _; apply u1_cmp_jnz
    · intro hc; have := vkPoly_ugt_true hc; rw [vkPoly_bv64_ofNat_toNat hNeg64] at this; omega
    intro _
    apply u1_wp_dec_limb0 hLimRo hmArr2 hLen64 (by omega); intro lo1 hLo1
    apply u1_wp_dec_limb1 hLimRo hmArr2 hLen64 (by omega) hLo1; intro lo2 hLo2
    apply u1_wp_dec_limb2 hLimRo hmArr2 hLen64 (by omega); intro hi1 hHi1
    apply u1_wp_dec_limb3 hLimRo hmArr2 hLen64 (by omega) hLo2 hHi1; intro hi2 hMValEq; dsimp only
    change vkPolyU128 lo2 hi2 = mVal fi at hMValEq
    intro Jmq ⟨hJmq, _⟩
    suffices hMq : ∀ mq : BitVec 64, mq.toNat = vkPolyPbtHom4MaxQ modeBv.toNat fi.val →
        Jmq.1 (mq, ()) ml2 by
      apply u1_cmp_jnz
      · intro hcMNz
        have hMNz : modeBv.toNat ≠ 0 := fun h => vkPoly_ne_true hcMNz (BitVec.eq_of_toNat_eq h)
        intro Jmq2 ⟨hJmq2, _⟩
        have hMq2 : ∀ mq : BitVec 64, mq.toNat = vkPolyPbtHom4MaxQ modeBv.toNat fi.val →
            Jmq2.1 (mq, ()) ml2 := fun mq hm => hJmq2 _ ml2 (hMq mq hm)
        apply u1_cmp_jnz
        · intro hcI3
          have hI3 : fi.val < 3 := by have := vkPoly_ult_true hcI3; dsimp only [fi]; omega
          exact hMq2 _ (by simp [vkPolyPbtHom4MaxQ, hMNz, hI3, vkPolyCoordBound])
        · intro hcIGe3
          have hIGe3 : ¬(fi.val < 3) := by have := vkPoly_ult_false hcIGe3; dsimp only [fi]; omega
          exact hMq2 _ (by simp [vkPolyPbtHom4MaxQ, hMNz, hIGe3, vkPolyPlaneDBound])
      · intro hcM0
        have hM0 : modeBv.toNat = 0 := congrArg BitVec.toNat (vkPoly_ne_false hcM0)
        exact hMq _ (by simp [vkPolyPbtHom4MaxQ, hM0, vkPolyHomBound])
    intro mq hMqEq; apply hJmq; clear hJmq; dsimp only
    apply wp_call_of_spec; apply hDiv128; dsimp only [brepVkDivU128BoundedSpec, vals, Arg.val]
    rw [hMValEq, hGcdAll, hMqEq]
    have hMqLtMax : vkPolyPbtHom4MaxQ modeBv.toNat fi.val < 0xFFFFFFFFFFFFFFFF := by
      unfold vkPolyPbtHom4MaxQ vkPolyHomBound vkPolyCoordBound vkPolyPlaneDBound
      split
      · decide
      · split <;> decide
    apply u1_cmp_jnz
    · intro hcOvf
      have hGt : mVal fi / vkPolyPbtHom4Gcd limbs nums > vkPolyPbtHom4MaxQ modeBv.toNat fi.val := by
        have hEq := vkPoly_eq_true hcOvf
        by_cases hC : vkPolyPbtHom4Gcd limbs nums = 0 ∨
            mVal fi / vkPolyPbtHom4Gcd limbs nums > vkPolyPbtHom4MaxQ modeBv.toNat fi.val
        · rcases hC with h0 | hgt
          · omega
          · exact hgt
        · simp only [hC, ↓reduceIte] at hEq
          have hN := congrArg BitVec.toNat hEq
          rw [vkPoly_bv64_ofNat_toNat (by omega),
            show (18446744073709551615 : BitVec 64).toNat = 0xFFFFFFFFFFFFFFFF from rfl] at hN
          omega
      apply u1_cmp_jnz
      · intro _; exact hRetErr 5#64 ml2 (Or.inl rfl)
          (fun h => by have := h.2.2.1 fi; dsimp only [mVal] at hGt; omega) hm2Buf
      · intro _; exact hRetErr 6#64 ml2 (Or.inr rfl)
          (fun h => by have := h.2.2.1 fi; dsimp only [mVal] at hGt; omega) hm2Buf
    intro hcNotOvf
    have hQLe : mVal fi / vkPolyPbtHom4Gcd limbs nums ≤ vkPolyPbtHom4MaxQ modeBv.toNat fi.val := by
      by_cases hgt : mVal fi / vkPolyPbtHom4Gcd limbs nums > vkPolyPbtHom4MaxQ modeBv.toNat fi.val
      · have hC : vkPolyPbtHom4Gcd limbs nums = 0 ∨
            mVal fi / vkPolyPbtHom4Gcd limbs nums > vkPolyPbtHom4MaxQ modeBv.toNat fi.val :=
          Or.inr hgt
        simp only [hC, ↓reduceIte] at hcNotOvf
        exact absurd rfl (vkPoly_eq_false hcNotOvf)
      · omega
    have hNotC : ¬(vkPolyPbtHom4Gcd limbs nums = 0 ∨
        mVal fi / vkPolyPbtHom4Gcd limbs nums > vkPolyPbtHom4MaxQ modeBv.toNat fi.val) := by omega
    simp only [hNotC, ↓reduceIte]
    intro Jq0 ⟨hJq0, _⟩
    suffices hQ0 : (modeBv.toNat = 0 → i2.toNat = 3 → 0 < mVal 3 / vkPolyPbtHom4Gcd limbs nums) →
        Jq0.1 () ml2 by
      apply u1_cmp_jnz
      · intro hcM0
        have hM0 : modeBv.toNat = 0 := congrArg BitVec.toNat (vkPoly_eq_true hcM0)
        apply u1_cmp_jnz
        · intro hcI3
          have hI3 : i2.toNat = 3 := by have := congrArg BitVec.toNat (vkPoly_eq_true hcI3); omega
          have hFi3 : fi = 3 := Fin.ext hI3
          apply u1_cmp_jnz
          · intro hcQZ
            have hQZ : mVal 3 / vkPolyPbtHom4Gcd limbs nums = 0 := by
              have h := congrArg BitVec.toNat (vkPoly_eq_true hcQZ)
              rw [vkPoly_bv64_ofNat_toNat (by omega), hFi3] at h; exact h
            exact hRetErr 5#64 ml2 (Or.inl rfl)
              (fun h => by have := h.2.2.2 hM0; dsimp only [mVal] at hQZ; omega) hm2Buf
          · intro hcQNz
            have hQNz : 0 < mVal 3 / vkPolyPbtHom4Gcd limbs nums := by
              have hne := vkPoly_eq_false hcQNz
              by_cases hz : mVal 3 / vkPolyPbtHom4Gcd limbs nums = 0
              · exact absurd (by rw [hFi3, hz]; rfl) hne
              · exact Nat.pos_of_ne_zero hz
            exact hQ0 (fun _ _ => hQNz)
        · intro hcINe3
          have hINe3 : i2.toNat ≠ 3 := fun h =>
            vkPoly_eq_false hcINe3 (BitVec.eq_of_toNat_eq (by omega))
          exact hQ0 (fun _ h3 => absurd h3 hINe3)
      · intro hcMNz
        have hMNz : modeBv.toNat ≠ 0 := fun h => vkPoly_eq_false hcMNz (BitVec.eq_of_toNat_eq h)
        exact hQ0 (fun h0 _ => absurd h0 hMNz)
    intro hW2Step; apply hJq0; clear hJq0; dsimp only
    intro Jen ⟨hJen, _⟩
    suffices hEn : ∀ en : BitVec 64,
        en.toNat = (if modeBv.toNat = 2 then 1 - (nums fi).neg else (nums fi).neg) →
        Jen.1 (en, ()) ml2 by
      apply u1_cmp_jnz
      · intro hcM2
        have hM2 : modeBv.toNat = 2 := by have := congrArg BitVec.toNat (vkPoly_eq_true hcM2); omega
        apply u1_sub_iv
        refine hEn _ ?_
        dsimp only [Arg.val]
        rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hNeg64]; omega),
          vkPoly_bv64_ofNat_toNat hNeg64]; simp [hM2]
      · intro hcMNe2
        have hMNe2 : modeBv.toNat ≠ 2 := fun h =>
          vkPoly_eq_false hcMNe2 (BitVec.eq_of_toNat_eq (by omega))
        exact hEn _ (by dsimp only [Arg.val]; rw [vkPoly_bv64_ofNat_toNat hNeg64]; simp [hMNe2])
    intro en hEnEq; apply hJen; clear hJen; dsimp only
    intro Jsv ⟨hJsv, _⟩
    suffices hSv : ∀ sv : BitVec 64, sv = vkPolyPbtHom4Word limbs nums modeBv.toNat fi →
        Jsv.1 (sv, ()) ml2 by
      apply u1_cmp_jnz
      · intro hcEnNz
        have hNz : (if modeBv.toNat = 2 then 1 - (nums fi).neg else (nums fi).neg) ≠ 0 := by
          have hne := vkPoly_ne_true hcEnNz; intro hz; exact hne (BitVec.eq_of_toNat_eq (by omega))
        apply u1_sub_iv
        exact hSv _ (by dsimp only; unfold vkPolyPbtHom4Word; simp [hNz, mVal])
      · intro hcEnZ
        have hZ : (if modeBv.toNat = 2 then 1 - (nums fi).neg else (nums fi).neg) = 0 := by
          have h := congrArg BitVec.toNat (vkPoly_ne_false hcEnZ); omega
        exact hSv _ (by unfold vkPolyPbtHom4Word; simp [hZ, mVal])
    intro sv hSvEq; apply hJsv; clear hJsv; dsimp only
    intro Jst ⟨hJst, _⟩
    have hStepSt : ∀ (idx : Nat) (hIdx : idx < 4), idx = i2.toNat →
        Jst.1 () (storeMem ml2 i64 (outPtr + BitVec.ofNat 64 (8 * idx)) sv) := fun idx _ hEq => by
      have ⟨_, hm'⟩ := vkPoly_stIdx idx sv (by omega) hmArr2
      apply hJst () _; apply u1_add_vi
      have hInc := vkPoly_bv64_add1_toNat (x := i2) (by omega)
      refine ih2 (i2 + 1, ()) _ (by dsimp only; rw [hInc]; omega)
        ⟨by rw [hInc]; omega, fun j hj => ?_, fun hM0 h4 => ?_, ws2.set idx sv,
         by simp [hWL2], fun j hj => ?_, hm'⟩
      · rw [hInc] at hj
        by_cases heq : j.val = i2.toNat
        · have : j = fi := Fin.ext heq; subst this; exact hQLe
        · exact hBnd2 j (by omega)
      · rw [hInc] at h4; exact hW2Step hM0 (by omega)
      · rw [hInc] at hj
        by_cases heq : j.val = i2.toNat
        · have : j = fi := Fin.ext heq; subst this
          rw [show idx = fi.val from hEq, vkPoly_getD_set_self _ (by omega)]; exact hSvEq
        · rw [vkPoly_getD_set_ne _ (by omega)]; exact hOut2 j (by omega)
    exact u1_wp_st4 hi2Lt hWL2 hmArr2 hStepSt
  -- Pass 2 done (`i2 = 4`): return `1#64` with EXACT reduced words & full `Valid ∧ InBounds`!
  intro hcI2Ge4; dsimp only at hcI2Ge4
  have hi2Eq4 : i2.toNat = 4 := by have := vkPoly_ult_false hcI2Ge4; omega
  have hInBndAll : vkPolyPbtHom4InBounds limbs nums modeBv.toNat :=
    ⟨hGPos, fun j => hBnd2 j (by omega), fun h0 => hW2Pos h0 hi2Eq4⟩
  have hWsEq : ws2 =
      [ vkPolyPbtHom4Word limbs nums modeBv.toNat 0, vkPolyPbtHom4Word limbs nums modeBv.toNat 1
      , vkPolyPbtHom4Word limbs nums modeBv.toNat 2
      , vkPolyPbtHom4Word limbs nums modeBv.toNat 3 ] := by
    rcases ws2 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hWL2
    rw [show w0 = vkPolyPbtHom4Word limbs nums modeBv.toNat 0 from hOut2 0 (by omega),
      show w1 = vkPolyPbtHom4Word limbs nums modeBv.toNat 1 from hOut2 1 (by omega),
      show w2 = vkPolyPbtHom4Word limbs nums modeBv.toNat 2 from hOut2 2 (by omega),
      show w3 = vkPolyPbtHom4Word limbs nums modeBv.toNat 3 from hOut2 3 (by omega)]
  refine hQ 1#64 ml2 (Or.inl rfl) (vkPoly_sep_eq_weaken hRStat hm2Buf)
    ⟨fun _ => ⟨hValidAll, hInBndAll⟩, fun _ => rfl⟩
    (fun _ => hWsEq ▸ vkPoly_sep_eq_weaken hRStat hmArr2)

#assert_std3 brep_vk_decode_pbt_hom4_wp

end LeanQbe.T.Examples.BRep.Proofs
