/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Multi-Limb (`nb ≥ 2`) Möller-Granlund Division WP Proofs (`DivModNb2`)

Modular sub-expression WP proofs for the `nb ≥ 2` path of `bn_divmod`:
- `divmodNb2Tail_wp`: un-normalization (`s == 0` / `s > 0`), quotient shift-down, zero upper limbs
- `divmodNb2Submul_wp`: 4× split-chain `submul_1` + 1× tail + conditional pointer-walk add-back
- `divmodNb2JLoop_wp`: outer `j` down-loop (`u1 >= d1` / `div21` + 2-step `d0` check + `submul_1`)
- `divmodNb2_wp`: normalization (`s == 0` / `s > 0`) + `d0` load + handoff to `divmodNb2JLoop_wp`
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

/-! ## 1. Local Pure-Step Tactic & List/Address Helpers -/

private theorem bv64_0_eq : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_eq : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_eq : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_3_eq : (3 : BitVec 64) = 3#64 := rfl
private theorem bv64_4_eq : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_8_eq : (8 : BitVec 64) = 8#64 := rfl
private theorem bv64_64_eq : (64 : BitVec 64) = 64#64 := rfl

private def addcCarry (n : Nat) (a b : BitVec n) (c : Bool) : Bool :=
  decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat)

private def subbBorrow (n : Nat) (a b : BitVec n) (c : Bool) : Bool :=
  decide (a.toNat < b.toNat + c.toNat)

private theorem wp_let_addc_clean {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (args : Tup (Arg Val) [.bits n, .bits n, .bool])
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.addc n) args) k) m =
      wp Γ Q X (k (args.1.val + args.2.1.val + BitVec.ofNat n args.2.2.1.val.toNat,
        addcCarry n args.1.val args.2.1.val args.2.2.1.val, ())) m :=
  wp_let_addc_eq n args k

private theorem wp_let_subb_clean {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (args : Tup (Arg Val) [.bits n, .bits n, .bool])
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.subb n) args) k) m =
      wp Γ Q X (k (args.1.val - args.2.1.val - BitVec.ofNat n args.2.2.1.val.toNat,
        subbBorrow n args.1.val args.2.1.val args.2.2.1.val, ())) m :=
  wp_let_subb_eq n args k

local macro "step_pure" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq,
      LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_cmp_eq,
      wp_let_addc_clean, wp_let_subb_clean,
      LeanQbe.T.wp_let_umulw_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get,
      bv64_0_eq, bv64_1_eq, bv64_2_eq, bv64_3_eq, bv64_4_eq, bv64_8_eq, bv64_64_eq,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

local macro "step_jump" : tactic =>
  `(tactic| simp only [LeanQbe.T.wp_jump, LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
    LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
    bv64_0_eq, bv64_1_eq, bv64_2_eq, bv64_3_eq, bv64_4_eq, bv64_8_eq, bv64_64_eq])

private theorem bv64_mul8_ofNat (i : Nat) :
    BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_comm]

private theorem bv64_8_mul_eq (x : BitVec 64) :
    8#64 * x = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

private theorem bv64_add_ofNat (x : BitVec 64) (b : Nat) :
    x + BitVec.ofNat 64 b = BitVec.ofNat 64 (x.toNat + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

private theorem bv64_sub_ofNat {x : BitVec 64} {c : Nat} (hle : c ≤ x.toNat) :
    x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat - c) := by
  apply BitVec.eq_of_toNat_eq
  have hc : c < 2 ^ 64 := Nat.lt_of_le_of_lt hle x.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem bv64_add_sub_ofNat {x y : BitVec 64} {c : Nat}
    (hle : c ≤ x.toNat + y.toNat) (hlt : x.toNat + y.toNat < 2 ^ 64) :
    x + y - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat + y.toNat - c) := by
  have hxy : (x + y).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  rw [bv64_sub_ofNat (by rw [hxy]; exact hle), hxy]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
      exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ptr_step8 (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (8 * k) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv64_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]

private theorem wp_load_a {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k aXs[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_load_b {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = b + BitVec.ofNat 64 (8 * i)) (hi : i < bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k bXs[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 a aXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_load_q {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = q + BitVec.ofNat 64 (8 * i)) (hi : i < qXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k qXs[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 r rXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_store_q {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont []}
    (heq : addr.val = q + BitVec.ofNat 64 (8 * i)) (hi : i < qXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : ∀ m',
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q (qXs.set i v.val) ⋆ array64 r rXs ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 r rXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) fun m' hm' => hk m' (sep_cast hm' (by ac_rfl))

private theorem wp_load_r {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k rXs[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_store_r {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont []}
    (heq : addr.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : ∀ m',
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r (rXs.set i v.val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ R)
    heq hi (sep_cast hm (by ac_rfl)) fun m' hm' => hk m' (sep_cast hm' (by ac_rfl))

private theorem wp_load_rWin {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rWin.length)
    (hm : (array64 qj qWin ⋆ array64 r rWin ⋆ R) m)
    (hk : wp Γ Q X (k rWin[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 qj qWin ⋆ R) heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_load_qWin {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : BitVec 64 → Expr Val Cont []}
    (heq : addr.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ array64 r rWin ⋆ R) m)
    (hk : wp Γ Q X (k qWin[i]) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 (R := array64 r rWin ⋆ R) heq hi (sep_cast hm (by ac_rfl)) hk

private theorem wp_store_qWin {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont []}
    (heq : addr.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ array64 r rWin ⋆ R) m)
    (hk : ∀ m', (array64 qj (qWin.set i v.val) ⋆ array64 r rWin ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 r rWin ⋆ R) heq hi (sep_cast hm (by ac_rfl))
    fun m' hm' => hk m' (sep_cast hm' (by ac_rfl))

private theorem array64_split3_loc (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 : Nat)
    (hk : k1 + k2 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
        array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) (xs.drop (k1 + k2))) := by
  rw [array64_split2 a xs k1 (by omega)]
  have hk2 : k2 ≤ (xs.drop k1).length := by simp; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * k1)) (xs.drop k1) k2 hk2,
    BitVec.add_assoc, bv64_ofNat_add, show 8 * k1 + 8 * k2 = 8 * (k1 + k2) by omega,
    List.drop_drop, ← sep_assoc]

private theorem array64_join3_loc (a : BitVec 64) (s1 s2 s3 : List (BitVec 64)) (k1 k2 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) :
    (array64 a s1 ⋆
      array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
      array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3) =
      array64 a (s1 ++ s2 ++ s3) := by
  rw [array64_append, array64_append, List.length_append, h1, h2, sep_assoc]

private theorem limbsVal_take_set_ge (xs : List (BitVec 64)) {k n : Nat} (v : BitVec 64)
    (hge : n ≤ k) :
    (xs.set k v).take n = xs.take n := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro i h1 h2
    simp only [List.getElem_take]
    have hlt : i < n := Nat.lt_of_lt_of_le h1 (List.length_take_le n _)
    rw [List.getElem_set_ne (by omega : k ≠ i)]

private theorem limbsVal_take_add4 (xs : List (BitVec 64)) (i : Nat)
    (h : i + 4 ≤ xs.length) :
    limbsVal (xs.take (i + 4)) =
      limbsVal (xs.take i) + 2 ^ (64 * i) *
        limbsVal [xs[i]'(by omega), xs[i + 1]'(by omega),
                  xs[i + 2]'(by omega), xs[i + 3]'(by omega)] := by
  have h1 := limbsVal_take_succ (xs := xs) (i := i + 3) (by omega)
  have h2 := limbsVal_take_succ (xs := xs) (i := i + 2) (by omega)
  have h3 := limbsVal_take_succ (xs := xs) (i := i + 1) (by omega)
  have h4 := limbsVal_take_succ (xs := xs) (i := i) (by omega)
  have hp1 : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hp2 : 2 ^ (64 * (i + 2)) = 2 ^ (64 * i) * (2 ^ 64 * 2 ^ 64) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hp3 : 2 ^ (64 * (i + 3)) = 2 ^ (64 * i) * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
  rw [show i + 4 = i + 3 + 1 by omega, h1, h2, h3, h4, hp1, hp2, hp3]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

private theorem set4_take (xs : List (BitVec 64)) (i : Nat) (o0 o1 o2 o3 : BitVec 64)
    (h : i + 4 ≤ xs.length) :
    let xs' := (((xs.set i o0).set (i + 1) o1).set (i + 2) o2).set (i + 3) o3
    limbsVal (xs'.take (i + 4)) =
      limbsVal (xs.take i) + 2 ^ (64 * i) * limbsVal [o0, o1, o2, o3] ∧
    xs'.drop (i + 4) = xs.drop (i + 4) := by
  intro xs'
  have hlen : xs'.length = xs.length := by simp [xs']
  have ht := limbsVal_take_add4 xs' i (by omega)
  have hti : xs'.take i = xs.take i := by
    dsimp only [xs']
    rw [limbsVal_take_set_ge _ _ (by omega), limbsVal_take_set_ge _ _ (by omega),
      limbsVal_take_set_ge _ _ (by omega), limbsVal_take_set_ge _ _ (by omega)]
  have hg0 : xs'[i]'(by omega) = o0 := by
    dsimp only [xs']
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_self]
  have hg1 : xs'[i + 1]'(by omega) = o1 := by
    dsimp only [xs']
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
  have hg2 : xs'[i + 2]'(by omega) = o2 := by
    dsimp only [xs']
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hg3 : xs'[i + 3]'(by omega) = o3 := by
    dsimp only [xs']
    rw [List.getElem_set_self]
  rw [hti, hg0, hg1, hg2, hg3] at ht
  refine ⟨ht, ?_⟩
  dsimp only [xs']
  rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega),
    List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]

/-! ## 2. Tail: Un-Normalization, Quotient Shift-Down & Zero Upper Limbs (`divmodNb2Tail_wp`) -/

set_option linter.unusedVariables false in
public theorem divmodNb2Tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s u_top q_lo j : BitVec 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLeNa : nb.toNat ≤ na.toNat)
    (hsLt64 : s.toNat < 64)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hrNormLt : limbsVal (qXs.take nb.toNat) < limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat)
    (hEq : limbsVal (aXs.take na.toNat) * 2 ^ s.toNat =
      (q_lo.toNat + 2 ^ 64 * limbsVal ((qXs.drop nb.toNat).take (na.toNat - nb.toNat))) *
        (limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat) + limbsVal (qXs.take nb.toNat))
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodNb2TailExpr na nb q r s q_lo) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  let qHiVal := limbsVal ((qXs.drop nb.toNat).take (na.toNat - nb.toNat))
  have ⟨hqDiv, hrMod⟩ := divmod_unnorm_exact hbPos hEq hrNormLt
  unfold divmodNb2TailExpr
  refine LeanQbe.T.wp_join_group
    (fun (_ : Tup Val []) mR =>
      ∃ rFin : List (BitVec 64), rFin.length = rXs.length ∧
        limbsVal (rFin.take nb.toNat) = aVal % bVal ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rFin ⋆ R) mR)
    ?_ ?_
  · intro _ ⟨⟩ mR ⟨rFin, hrFinLen, hrFinVal, hmR⟩
    step_pure
    let qcntNat := na.toNat - nb.toNat
    have hqcntTo : (na - nb).toNat = qcntNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnbLeNa)
    have hqcntEq : na - nb = BitVec.ofNat 64 qcntNat := by
      apply BitVec.eq_of_toNat_eq
      rw [hqcntTo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := na.isLt; omega)]
    -- Shift-down loop: k = 0 .. qcnt, q[1 + k] = q[nb + k]
    refine wp_loop_inv
      (fun (kv : Tup Val [i64]) mK =>
        ∃ (kNat : Nat) (qCur : List (BitVec 64)) (hkLe : kNat ≤ qcntNat)
          (hqL : qCur.length = qXs.length),
          kv.1 = BitVec.ofNat 64 kNat ∧
          (∀ i (hi : i < kNat), qCur[1 + i]'(by dsimp only [qcntNat] at hkLe; omega) =
            qXs[nb.toNat + i]'(by dsimp only [qcntNat] at hkLe; omega)) ∧
          (∀ i (hi1 : kNat ≤ i) (hi2 : i < qcntNat),
            qCur[nb.toNat + i]'(by dsimp only [qcntNat] at *; omega) =
            qXs[nb.toNat + i]'(by dsimp only [qcntNat] at *; omega)) ∧
          (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rFin ⋆ R) mK)
      (fun (kv : Tup Val [i64]) _ => qcntNat - kv.1.toNat)
      (fun Jk hJk => by
        step_jump; apply hJk
        exact ⟨0, qXs, Nat.zero_le _, rfl, rfl, fun _ h => by omega, fun _ _ _ => rfl, hmR⟩)
      ?_
    intro Jk ⟨kBv, ⟨⟩⟩ mK ⟨kNat, qCur, hkLe, hqL, hkEq, hDone, hRem, hmK⟩ hRecK
    dsimp only at hkEq; subst kBv
    have hkLt64 : kNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega : kNat ≤ na.toNat) na.isLt
    have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat := ArrayCursorInv.toNat_ofNat_lt hkLt64
    step_pure
    by_cases hkLt : kNat < qcntNat
    · have hultT : (BitVec.ofNat 64 kNat).ult (na - nb) = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat, hqcntTo]; exact hkLt
      refine wp_jnz_true hultT ?_
      step_pure
      have hnbk_eq : nb + BitVec.ofNat 64 kNat = BitVec.ofNat 64 (nb.toNat + kNat) :=
        bv64_add_ofNat nb kNat
      have h1k_eq : 1#64 + BitVec.ofNat 64 kNat = BitVec.ofNat 64 (1 + kNat) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      refine wp_load_q (i := nb.toNat + kNat)
        (by dsimp only [Arg.val]; rw [hnbk_eq, bv64_mul8_ofNat]) (by omega) hmK ?_
      refine wp_store_q (i := 1 + kNat)
        (by dsimp only [Arg.val]; rw [h1k_eq, bv64_mul8_ofNat]) (by omega) hmK ?_
      intro mK' hmK'
      step_pure; step_jump
      have hk1Eq : BitVec.ofNat 64 kNat + 1#64 = BitVec.ofNat 64 (kNat + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      apply hRecK
      · dsimp only
        rw [hk1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hkToNat]; omega
      · refine ⟨kNat + 1, qCur.set (1 + kNat) (qCur[nb.toNat + kNat]'(by omega)),
          by omega, by simp [hqL], hk1Eq, ?_, ?_, hmK'⟩
        · intro i hi
          by_cases heq : i = kNat
          · subst heq; rw [List.getElem_set_self, hRem i (le_refl _) hkLt]
          · rw [List.getElem_set_ne (by omega)]; exact hDone i (by omega)
        · intro i hi1 hi2
          rw [List.getElem_set_ne (by omega)]
          exact hRem i (by omega) hi2
    · have hkEqCnt : kNat = qcntNat := by omega
      subst hkEqCnt
      have hultF : (BitVec.ofNat 64 qcntNat).ult (na - nb) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat, hqcntTo]; omega
      refine wp_jnz_false hultF ?_
      step_pure
      refine wp_store_q (i := 0) (by dsimp only [Arg.val]; simp) (by omega) hmK ?_
      intro m0 hm0
      let qSet0 := qCur.set 0 q_lo
      have hqSet0Val : limbsVal (qSet0.take (qcntNat + 1)) = q_lo.toNat + 2 ^ 64 * qHiVal := by
        have hsp := limbsVal_slice_split qSet0 0 1 (qcntNat + 1) (by omega)
          (by simp [qSet0, hqL]; omega)
        simp only [List.drop_zero, Nat.zero_add, Nat.add_sub_cancel, Nat.mul_one] at hsp
        have h0 : limbsVal (qSet0.take 1) = q_lo.toNat := by
          rw [list_take_succ_append (by simp [qSet0, hqL]; omega)]
          simp [qSet0]
        have hdrop : (qSet0.drop 1).take qcntNat = (qXs.drop nb.toNat).take qcntNat := by
          apply List.ext_getElem
          · simp [qSet0, hqL]; omega
          · intro i h1 h2
            have hi : i < qcntNat := by simp [List.length_take] at h1; omega
            simp only [List.getElem_take, List.getElem_drop, qSet0]
            rw [List.getElem_set_ne (by omega)]
            exact hDone i hi
        rw [h0, hdrop] at hsp
        exact hsp
      step_pure
      -- Zero loop: k = qcnt + 1 .. na, q[k] = 0
      refine wp_loop_inv
        (fun (kv : Tup Val [i64]) mZ =>
          ∃ (zNat : Nat) (qZ : List (BitVec 64)),
            qcntNat + 1 ≤ zNat ∧ zNat ≤ na.toNat ∧ kv.1 = BitVec.ofNat 64 zNat ∧
            qZ.length = qXs.length ∧
            limbsVal (qZ.take zNat) = q_lo.toNat + 2 ^ 64 * qHiVal ∧
            (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qZ ⋆ array64 r rFin ⋆ R) mZ)
        (fun (kv : Tup Val [i64]) _ => na.toNat - kv.1.toNat)
        (fun Jz hJz => by
          step_jump; apply hJz
          have hinit : na - nb + 1#64 = BitVec.ofNat 64 (qcntNat + 1) := by
            rw [hqcntEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          exact ⟨qcntNat + 1, qSet0, le_refl _, by omega, hinit,
            by simp [qSet0, hqL], hqSet0Val, hm0⟩)
        ?_
      intro Jz ⟨zBv, ⟨⟩⟩ mZ ⟨zNat, qZ, hzGe, hzLe, hzEq, hqZL, hqZVal, hmZ⟩ hRecZ
      dsimp only at hzEq; subst zBv
      have hzLt64 : zNat < 2 ^ 64 := Nat.lt_of_le_of_lt hzLe na.isLt
      have hzToNat : (BitVec.ofNat 64 zNat).toNat = zNat := ArrayCursorInv.toNat_ofNat_lt hzLt64
      step_pure
      by_cases hzLt : zNat < na.toNat
      · have hultT : (BitVec.ofNat 64 zNat).ult na = true := by
          rw [BitVec.ult, decide_eq_true_eq, hzToNat]; exact hzLt
        refine wp_jnz_true hultT ?_
        step_pure
        refine wp_store_q (i := zNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmZ ?_
        intro mZ' hmZ'
        step_pure; step_jump
        have hz1Eq : BitVec.ofNat 64 zNat + 1#64 = BitVec.ofNat 64 (zNat + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
        apply hRecZ
        · dsimp only
          rw [hz1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hzToNat]; omega
        · refine ⟨zNat + 1, qZ.set zNat 0#64, by omega, by omega, hz1Eq, by simp [hqZL], ?_, hmZ'⟩
          rw [limbsVal_take_set_succ qZ 0#64 (by omega), hqZVal]
          simp
      · have hzEqNa : zNat = na.toNat := by omega
        subst hzEqNa
        have hultF : (BitVec.ofNat 64 na.toNat).ult na = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hzToNat]; omega
        refine wp_jnz_false hultF ?_
        rw [wp_ret]
        exact hQ qZ rFin mZ hqZL hrFinLen (hqZVal.trans hqDiv) hrFinVal hmZ
  · -- Un-normalize `q[0..nb)` into `r[0..nb)`
    intro Jr hJr
    step_pure
    by_cases hs0 : s = 0#64
    · have hbeqT : (s == 0#64) = true := by rw [hs0]; rfl
      refine wp_jnz_true hbeqT ?_
      have hrEq0 : limbsVal (qXs.take nb.toNat) = aVal % bVal := by
        simpa [hs0, show (0#64 : BitVec 64).toNat = 0 from rfl] using hrMod
      refine wp_loop_inv
        (fun (iv : Tup Val [i64]) mI =>
          ∃ (iNat : Nat) (rCur : List (BitVec 64)),
            iNat ≤ nb.toNat ∧ iv.1 = BitVec.ofNat 64 iNat ∧ rCur.length = rXs.length ∧
            limbsVal (rCur.take iNat) = limbsVal (qXs.take iNat) ∧
            (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rCur ⋆ R) mI)
        (fun (iv : Tup Val [i64]) _ => nb.toNat - iv.1.toNat)
        (fun Ji hJi => by
          step_jump; apply hJi
          exact ⟨0, rXs, Nat.zero_le _, rfl, rfl, by simp, hm⟩)
        ?_
      intro Ji ⟨iBv, ⟨⟩⟩ mI ⟨iNat, rCur, hiLe, hiEq, hrL, hrVal, hmI⟩ hRecI
      dsimp only at hiEq; subst iBv
      have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe nb.isLt
      have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
      step_pure
      by_cases hiLt : iNat < nb.toNat
      · have hultT : (BitVec.ofNat 64 iNat).ult nb = true := by
          rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hiLt
        refine wp_jnz_true hultT ?_
        step_pure
        refine wp_load_q (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        refine wp_store_r (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        intro mI' hmI'
        step_pure; step_jump
        have hi1Eq : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
        apply hRecI
        · dsimp only
          rw [hi1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hiToNat]; omega
        · refine ⟨iNat + 1, rCur.set iNat (qXs[iNat]'(by omega)), by omega,
            hi1Eq, by simp [hrL], ?_, hmI'⟩
          rw [limbsVal_take_set_succ rCur _ (by omega), limbsVal_take_succ (by omega), hrVal]
      · have hiEqNb : iNat = nb.toNat := by omega
        subst hiEqNb
        have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
        refine wp_jnz_false hultF ?_
        step_jump
        exact hJr () mI ⟨rCur, hrL, hrVal.trans hrEq0, hmI⟩
    · have hbeqF : (s == 0#64) = false := beq_false_of_ne hs0
      have hsPos : 0 < s.toNat := bv64_toNat_pos_of_ne hs0
      have h64s : (64#64 - s).toNat = 64 - s.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change s.toNat ≤ 64; omega))
      have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
      have h64sMod : (64#64 - s).toNat % 64 = 64 - s.toNat := by
        rw [h64s, Nat.mod_eq_of_lt (by omega)]
      refine wp_jnz_false hbeqF ?_
      step_pure
      refine wp_loop_inv
        (fun (iv : Tup Val [i64]) mI =>
        ∃ (iNat : Nat) (rCur : List (BitVec 64)) (hiLe : iNat ≤ nb.toNat - 1)
          (hrL : rCur.length = rXs.length),
          iv.1 = BitVec.ofNat 64 iNat ∧
          (∀ k (hk : k < iNat),
            rCur[k]'(by have := hiLe; have := hrL; omega) =
              ((qXs[k]'(by have := hiLe; omega)) >>> s.toNat) |||
              ((qXs[k + 1]'(by have := hiLe; omega)) <<< (64 - s.toNat))) ∧
          (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rCur ⋆ R) mI)
        (fun (iv : Tup Val [i64]) _ => nb.toNat - 1 - iv.1.toNat)
        (fun Ji hJi => by
          step_jump; apply hJi
          exact ⟨0, rXs, Nat.zero_le _, rfl, rfl, fun _ h => by omega, hm⟩)
        ?_
      intro Ji ⟨iBv, ⟨⟩⟩ mI ⟨iNat, rCur, hiLe, hrL, hiEq, hShr, hmI⟩ hRecI
      dsimp only at hiEq; subst iBv
      have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega : iNat ≤ nb.toNat) nb.isLt
      have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
      have hi1Eq : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      step_pure
      by_cases hiLt : iNat + 1 < nb.toNat
      · have hultT : (BitVec.ofNat 64 iNat + 1#64).ult nb = true := by
          rw [BitVec.ult, decide_eq_true_eq, hi1Eq,
            ArrayCursorInv.toNat_ofNat_lt (by omega)]
          exact hiLt
        refine wp_jnz_true hultT ?_
        step_pure
        refine wp_load_q (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        step_pure
        refine wp_load_q (i := iNat + 1)
          (by dsimp only [Arg.val]; rw [hi1Eq, bv64_mul8_ofNat]) (by omega) hmI ?_
        step_pure
        refine wp_store_r (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        intro mI' hmI'
        step_pure; step_jump
        apply hRecI
        · dsimp only
          rw [hi1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hiToNat]; omega
        · refine ⟨iNat + 1, rCur.set iNat (((qXs[iNat]'(by omega)) >>> (s.toNat % 64)) |||
              ((qXs[iNat + 1]'(by omega)) <<< ((64#64 - s).toNat % 64))),
            by omega, by simp [hrL], hi1Eq, ?_, hmI'⟩
          intro k hk
          by_cases heq : k = iNat
          · subst heq; rw [List.getElem_set_self, hsMod, h64sMod]
          · rw [List.getElem_set_ne (by omega)]; exact hShr k (by omega)
      · have hiEqTop : iNat = nb.toNat - 1 := by omega
        subst hiEqTop
        have hultF : (BitVec.ofNat 64 (nb.toNat - 1) + 1#64).ult nb = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hi1Eq,
            ArrayCursorInv.toNat_ofNat_lt (by omega)]
          omega
        refine wp_jnz_false hultF ?_
        step_pure
        have hnb1Eq : nb - 1#64 = BitVec.ofNat 64 (nb.toNat - 1) :=
          bv64_sub_ofNat (by omega)
        refine wp_load_q (i := nb.toNat - 1)
          (by dsimp only [Arg.val]; rw [hnb1Eq, bv64_mul8_ofNat]) (by omega) hmI ?_
        step_pure
        refine wp_store_r (i := nb.toNat - 1)
          (by dsimp only [Arg.val]; rw [hnb1Eq, bv64_mul8_ofNat]) (by omega) hmI ?_
        intro mF hmF
        step_jump
        let rFin := rCur.set (nb.toNat - 1) ((qXs[nb.toNat - 1]'(by omega)) >>> (s.toNat % 64))
        refine hJr () mF ⟨rFin, by simp [rFin, hrL], ?_, hmF⟩
        have hshr := limbsVal_shr_exact qXs rFin nb.toNat s.toNat (by omega) hsLt64
          (by omega) (by dsimp only [rFin]; rw [List.length_set, hrL]; omega)
          (by dsimp only [rFin]; rw [List.getElem_set_self, hsMod])
          (fun k hk => by
            dsimp only [rFin]; rw [List.getElem_set_ne (by omega)]; exact hShr k (by omega))
        exact hshr.trans hrMod

/-! ## 3. `submul_1` (4× + 1× Tail) + Pointer-Walk `add_in_place` (`divmodNb2Submul_wp`) -/

private theorem submul_reassemble {a b q r : BitVec 64}
    {aXs bXs qXs rXs qWin : List (BitVec 64)} {j nb : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hjNb : j.toNat + nb.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hqWLen : qWin.length = nb.toNat)
    (hm' : (array64 (q + 8#64 * j) qWin ⋆ array64 r (rXs.take nb.toNat) ⋆
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q (qXs.take j.toNat) ⋆
        array64 (q + BitVec.ofNat 64 (8 * (j.toNat + nb.toNat)))
          (qXs.drop (j.toNat + nb.toNat)) ⋆
        array64 (r + BitVec.ofNat 64 (8 * nb.toNat)) (rXs.drop nb.toNat) ⋆ R)) m') :
    let qMid := qXs.take j.toNat ++ qWin ++ qXs.drop (j.toNat + nb.toNat)
    qMid.length = qXs.length ∧
    qMid.take j.toNat = qXs.take j.toNat ∧
    (qMid.drop j.toNat).take nb.toNat = qWin ∧
    qMid.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qMid ⋆ array64 r rXs ⋆ R) m' := by
  let qLo := qXs.take j.toNat
  let qHi := qXs.drop (j.toNat + nb.toNat)
  have hqLoLen : qLo.length = j.toNat := by simp [qLo]; omega
  have hqHiLen : qHi.length = qXs.length - (j.toNat + nb.toNat) := by simp [qHi]
  let qMid := qLo ++ qWin ++ qHi
  have hlen : qMid.length = qXs.length := by simp [qMid, hqLoLen, hqWLen, hqHiLen]; omega
  have htk : qMid.take j.toNat = qXs.take j.toNat := by
    dsimp only [qMid]
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hwin : (qMid.drop j.toNat).take nb.toNat = qWin := by simp [qMid, hqLoLen, hqWLen]
  have hdr : qMid.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) := by
    dsimp only [qMid, qHi]
    rw [List.drop_append, List.length_append, hqLoLen, hqWLen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [List.length_append, hqLoLen, hqWLen]; exact le_refl _),
      List.nil_append]
  have hmem : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qMid ⋆ array64 r rXs ⋆ R) m' := by
    have hjq := array64_join3_loc q qLo qWin qHi j.toNat nb.toNat hqLoLen hqWLen
    have hjr := array64_split2 r rXs nb.toNat hnr
    rw [← hjq, hjr]
    rw [bv64_8_mul_eq] at hm'
    exact sep_cast hm' (by ac_rfl)
  exact ⟨hlen, htk, hwin, hdr, hmem⟩

private theorem submul_drop4_elems {qWin4 qWin0 : List (BitVec 64)} {i nb : Nat}
    (hqW4L : qWin4.length = nb) (hqWin0Len : qWin0.length = nb)
    (h4Le : i + 4 ≤ nb) (hDrop4 : qWin4.drop i = qWin0.drop i) :
    qWin4[i]'(by omega) = qWin0[i]'(by omega) ∧
    (∀ v0, (qWin4.set i v0)[i + 1]'(by simp [hqW4L]; omega) = qWin0[i + 1]'(by omega)) ∧
    (∀ v0 v1, ((qWin4.set i v0).set (i + 1) v1)[i + 2]'(by simp [hqW4L]; omega) =
      qWin0[i + 2]'(by omega)) ∧
    (∀ v0 v1 v2, (((qWin4.set i v0).set (i + 1) v1).set (i + 2) v2)[i + 3]'(by
        simp [hqW4L]; omega) = qWin0[i + 3]'(by omega)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun l => l[0]?) hDrop4
    simp [List.getElem?_drop, hqW4L, hqWin0Len, show i < nb by omega] at h; exact h
  · intro v0; rw [List.getElem_set_ne (by omega)]
    have h := congrArg (fun l => l[1]?) hDrop4
    simp [List.getElem?_drop, hqW4L, hqWin0Len, show i + 1 < nb by omega] at h; exact h
  · intro v0 v1; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    have h := congrArg (fun l => l[2]?) hDrop4
    simp [List.getElem?_drop, hqW4L, hqWin0Len, show i + 2 < nb by omega] at h; exact h
  · intro v0 v1 v2
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
    have h := congrArg (fun l => l[3]?) hDrop4
    simp [List.getElem?_drop, hqW4L, hqWin0Len, show i + 3 < nb by omega] at h; exact h

private theorem submul_qmid_set_split {qXs qMid qFin : List (BitVec 64)} {j nb U D : Nat}
    {qhFin : BitVec 64}
    (hnbGe2 : 2 ≤ nb) (hjNb : j + nb ≤ qXs.length)
    (hqMidL : qMid.length = qXs.length) (hqFinL : qFin.length = nb)
    (hqMidTk : qMid.take j = qXs.take j)
    (hqMidWin : (qMid.drop j).take nb = qFin)
    (hqMidDr : qMid.drop (j + nb) = qXs.drop (j + nb))
    (hqFinVal : limbsVal qFin = U % D) :
    let qXs' := qMid.set (j + nb - 1) qhFin
    qXs'.take j = qXs.take j ∧
    qXs'.drop (j + nb) = qXs.drop (j + nb) ∧
    (qMid[j + nb - 1]'(by omega)).toNat * 2 ^ (64 * (nb - 1)) +
      limbsVal ((qXs'.drop j).take (nb - 1)) = U % D := by
  dsimp only
  have htopElem : qMid[j + nb - 1]'(by omega) = qFin[nb - 1]'(by omega) := by
    have h := congrArg (fun l => l[nb - 1]?) hqMidWin
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show j + (nb - 1) = j + nb - 1 by omega,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  refine ⟨by rw [limbsVal_take_set_ge _ _ (by omega), hqMidTk],
    by rw [List.drop_set_of_lt (by omega), hqMidDr], ?_⟩
  rw [htopElem]
  have hsub : ((qMid.set (j + nb - 1) qhFin).drop j).take (nb - 1) = qFin.take (nb - 1) := by
    apply List.ext_getElem
    · simp [hqMidL, hqFinL]; omega
    · intro k hk1 hk2
      have hkLt : k < nb - 1 := Nat.lt_of_lt_of_le hk1 (List.length_take_le _ _)
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_set_ne (by omega)]
      have h := congrArg (fun l => l[k]?) hqMidWin
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
  rw [hsub]
  have hsp := limbsVal_take_succ (xs := qFin) (i := nb - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ nb),
    List.take_of_length_le (by omega : qFin.length ≤ nb)] at hsp
  rw [← hqFinVal, hsp, Nat.mul_comm (2 ^ (64 * (nb - 1))), Nat.add_comm]

private theorem submul_no_addback {u_top qh bw1 : BitVec 64} {U_lo U_new D nb : Nat}
    (hDpos : 0 < D) (hDlt : D < 2 ^ (64 * nb)) (hUnewLt : U_new < 2 ^ (64 * nb))
    (hqBounds : (u_top.toNat * 2 ^ (64 * nb) + U_lo) / D ≤ qh.toNat ∧
      qh.toNat ≤ (u_top.toNat * 2 ^ (64 * nb) + U_lo) / D + 1)
    (hSubEq : U_new + qh.toNat * D = U_lo + 2 ^ (64 * nb) * bw1.toNat)
    (hbwLe : u_top.ult bw1 = false) :
    qh.toNat = (u_top.toNat * 2 ^ (64 * nb) + U_lo) / D ∧
    U_new = (u_top.toNat * 2 ^ (64 * nb) + U_lo) % D := by
  let sAdd := U_new + D
  have hUaddLt : sAdd % 2 ^ (64 * nb) < 2 ^ (64 * nb) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hAddTriv : sAdd % 2 ^ (64 * nb) +
      (if decide (2 ^ (64 * nb) ≤ sAdd) then 1 else 0) * 2 ^ (64 * nb) = U_new + D := by
    by_cases hge : 2 ^ (64 * nb) ≤ sAdd
    · simp only [hge, decide_true, ↓reduceIte, Nat.one_mul]
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
  have ⟨h1, h2, _⟩ :=
    (divmod_qstep_exact hDpos hDlt hUnewLt hUaddLt hqBounds hSubEq hAddTriv).2 hbwLe
  exact ⟨h1, h2⟩

set_option linter.unusedVariables false in
public theorem divmodNb2Submul_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r u_top q_lo j_old j qh : BitVec 64}
    {Js : Tup Cont [[i64, i64, i64]]}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hjNbLe : j.toNat + nb.toNat ≤ na.toNat)
    (hnbMax : nb.toNat ≤ 2 ^ 61)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hDpos : 0 < limbsVal (rXs.take nb.toNat))
    (hqBounds :
      (u_top.toNat * 2 ^ (64 * nb.toNat) + limbsVal ((qXs.drop j.toNat).take nb.toNat)) /
        limbsVal (rXs.take nb.toNat) ≤ qh.toNat ∧
      qh.toNat ≤
        (u_top.toNat * 2 ^ (64 * nb.toNat) + limbsVal ((qXs.drop j.toNat).take nb.toNat)) /
          limbsVal (rXs.take nb.toNat) + 1)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hNext : ∀ (qXs' : List (BitVec 64)) (u_top' q_lo' : BitVec 64) (m' : Mem 64),
      (hqLen' : qXs'.length = qXs.length) →
      qXs'.take j.toNat = qXs.take j.toNat →
      qXs'.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) →
      let U := u_top.toNat * 2 ^ (64 * nb.toNat) + limbsVal ((qXs.drop j.toNat).take nb.toNat)
      let D := limbsVal (rXs.take nb.toNat)
      (0 < j.toNat →
        q_lo' = q_lo ∧
        (qXs'[j.toNat + nb.toNat - 1]'(by omega)).toNat = U / D ∧
        u_top'.toNat * 2 ^ (64 * (nb.toNat - 1)) +
          limbsVal ((qXs'.drop j.toNat).take (nb.toNat - 1)) = U % D ∧
        U % D < D) →
      (j.toNat = 0 →
        q_lo'.toNat = U / D ∧
        limbsVal (qXs'.take nb.toNat) = U % D ∧
        U % D < D) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs ⋆ R) m' →
      Js.1 (u_top', q_lo', j, ()) m') :
    wp Γ Q X (divmodNb2SubmulExpr nb q r Js u_top q_lo j qh) m := by
  let D := limbsVal (rXs.take nb.toNat)
  let qLo := qXs.take j.toNat
  let qWin0 := (qXs.drop j.toNat).take nb.toNat
  let qHi := qXs.drop (j.toNat + nb.toNat)
  let rWin := rXs.take nb.toNat
  let rTail := rXs.drop nb.toNat
  let qj := q + 8#64 * j
  have hqjEq : qj = q + BitVec.ofNat 64 (8 * j.toNat) := by
    dsimp only [qj]; rw [bv64_8_mul_eq]
  have hqLoLen : qLo.length = j.toNat := by simp [qLo]; omega
  have hqWin0Len : qWin0.length = nb.toNat := by simp [qWin0]; omega
  have hqHiLen : qHi.length = qXs.length - (j.toNat + nb.toNat) := by simp [qHi]
  have hrWinLen : rWin.length = nb.toNat := by simp [rWin]; omega
  have hDlt : D < 2 ^ (64 * nb.toNat) := by
    have h := limbsVal_lt_pow rWin
    simpa [rWin, D, hrWinLen] using h
  -- Split `q` into 3 slices (qLo, qWin0 at qj, qHi) and `r` into 2 slices (rWin, rTail)
  let Rframe : Mem 64 → Prop :=
    array64 a aXs ⋆ array64 b bXs ⋆ array64 q qLo ⋆
    array64 (q + BitVec.ofNat 64 (8 * (j.toNat + nb.toNat))) qHi ⋆
    array64 (r + BitVec.ofNat 64 (8 * nb.toNat)) rTail ⋆ R
  have hmSplit : (array64 qj qWin0 ⋆ array64 r rWin ⋆ Rframe) m := by
    have hsq := array64_split3_loc q qXs j.toNat nb.toNat (by omega)
    have hsr := array64_split2 r rXs nb.toNat hnr
    rw [hsq, hsr] at hm
    rw [hqjEq]
    exact sep_cast hm (by dsimp only [Rframe, qLo, qWin0, qHi, rWin, rTail]; ac_rfl)
  have hReassemble : ∀ (qWin : List (BitVec 64)) (m' : Mem 64),
      qWin.length = nb.toNat →
      (array64 qj qWin ⋆ array64 r rWin ⋆ Rframe) m' →
      let qMid := qLo ++ qWin ++ qHi
      qMid.length = qXs.length ∧
      qMid.take j.toNat = qXs.take j.toNat ∧
      (qMid.drop j.toNat).take nb.toNat = qWin ∧
      qMid.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qMid ⋆ array64 r rXs ⋆ R) m' :=
    fun qWin m' hqWLen hm' => submul_reassemble (by omega) hnr hqWLen hm'
  unfold divmodNb2SubmulExpr
  step_pure
  -- 1. 4× split-chain `submul_1` loop: state = (borrow, i)
  refine wp_loop_inv
    (fun (bi : Tup Val [i64, i64]) m4 =>
      ∃ (iNat : Nat) (qWin : List (BitVec 64)),
        iNat ≤ nb.toNat ∧ bi.2.1 = BitVec.ofNat 64 iNat ∧ qWin.length = nb.toNat ∧
        qWin.drop iNat = qWin0.drop iNat ∧
        limbsVal (qWin.take iNat) + qh.toNat * limbsVal (rWin.take iNat) =
          limbsVal (qWin0.take iNat) + 2 ^ (64 * iNat) * bi.1.toNat ∧
        (array64 qj qWin ⋆ array64 r rWin ⋆ Rframe) m4)
    (fun (bi : Tup Val [i64, i64]) _ => nb.toNat - bi.2.1.toNat)
    (fun J4 hJ4 => by
      step_jump; apply hJ4
      exact ⟨0, qWin0, Nat.zero_le _, rfl, hqWin0Len, rfl, by simp, hmSplit⟩)
    ?_
  intro J4 ⟨bw4, i4Bv, ⟨⟩⟩ m4 ⟨i4Nat, qWin4, hi4Le, hi4Eq, hqW4L, hDrop4, hInv4, hm4⟩ hRec4
  dsimp only at hi4Eq; subst i4Bv
  have hi4Lt64 : i4Nat < 2 ^ 64 := Nat.lt_of_le_of_lt hi4Le nb.isLt
  have hi4ToNat : (BitVec.ofNat 64 i4Nat).toNat = i4Nat := ArrayCursorInv.toNat_ofNat_lt hi4Lt64
  have hi4p1 : BitVec.ofNat 64 i4Nat + 1#64 = BitVec.ofNat 64 (i4Nat + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
  have hi4p2 : BitVec.ofNat 64 i4Nat + 2#64 = BitVec.ofNat 64 (i4Nat + 2) := by
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_add]
  have hi4p3 : BitVec.ofNat 64 i4Nat + 3#64 = BitVec.ofNat 64 (i4Nat + 3) := by
    rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, bv64_ofNat_add]
  have hi4p4 : BitVec.ofNat 64 i4Nat + 4#64 = BitVec.ofNat 64 (i4Nat + 4) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add]
  step_pure
  by_cases h4Le : i4Nat + 4 ≤ nb.toNat
  · have huleT : (BitVec.ofNat 64 i4Nat + 4#64).ule nb = true := by
      rw [BitVec.ule, decide_eq_true_eq, hi4p4,
        ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt h4Le nb.isLt)]
      exact h4Le
    refine wp_jnz_true huleT ?_
    step_pure
    refine wp_load_rWin (i := i4Nat)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hm4 ?_
    step_pure
    refine wp_load_rWin (i := i4Nat + 1)
      (by dsimp only [Arg.val]; rw [hi4p1, bv64_mul8_ofNat]) (by omega) hm4 ?_
    step_pure
    refine wp_load_rWin (i := i4Nat + 2)
      (by dsimp only [Arg.val]; rw [hi4p2, bv64_mul8_ofNat]) (by omega) hm4 ?_
    step_pure
    refine wp_load_rWin (i := i4Nat + 3)
      (by dsimp only [Arg.val]; rw [hi4p3, bv64_mul8_ofNat]) (by omega) hm4 ?_
    step_pure
    refine wp_load_qWin (i := i4Nat)
      (by dsimp only [Arg.val, qj]; rw [bv64_mul8_ofNat]) (by omega) hm4 ?_
    step_pure
    refine wp_store_qWin (i := i4Nat)
      (by dsimp only [Arg.val, qj]; rw [bv64_mul8_ofNat]) (by omega) hm4 ?_
    intro m4a hm4a
    step_pure
    refine wp_load_qWin (i := i4Nat + 1)
      (by dsimp only [Arg.val, qj]; rw [hi4p1, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4a ?_
    step_pure
    refine wp_store_qWin (i := i4Nat + 1)
      (by dsimp only [Arg.val, qj]; rw [hi4p1, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4a ?_
    intro m4b hm4b
    step_pure
    refine wp_load_qWin (i := i4Nat + 2)
      (by dsimp only [Arg.val, qj]; rw [hi4p2, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4b ?_
    step_pure
    refine wp_store_qWin (i := i4Nat + 2)
      (by dsimp only [Arg.val, qj]; rw [hi4p2, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4b ?_
    intro m4c hm4c
    step_pure
    refine wp_load_qWin (i := i4Nat + 3)
      (by dsimp only [Arg.val, qj]; rw [hi4p3, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4c ?_
    step_pure
    refine wp_store_qWin (i := i4Nat + 3)
      (by dsimp only [Arg.val, qj]; rw [hi4p3, bv64_mul8_ofNat]) (by simp [hqW4L]; omega) hm4c ?_
    intro m4d hm4d
    step_pure; step_jump
    -- Original qWin0 elements at i4Nat..i4Nat+3
    have ⟨hq0Eq, hq1Eq, hq2Eq, hq3Eq⟩ := submul_drop4_elems hqW4L hqWin0Len h4Le hDrop4
    apply hRec4
    · dsimp only
      rw [hi4p4, ArrayCursorInv.toNat_ofNat_lt (by omega), hi4ToNat]
      omega
    · refine ⟨i4Nat + 4, _, h4Le, hi4p4, by simp [hqW4L], ?_, ?_, hm4d⟩
      · rw [(set4_take qWin4 i4Nat _ _ _ _ (by omega)).2]
        have := congrArg (List.drop 4) hDrop4
        simpa [List.drop_drop, Nat.add_comm] using this
      · dsimp only [Arg.val, Val, addcCarry, subbBorrow] at hInv4 ⊢
        rw [(set4_take qWin4 i4Nat _ _ _ _ (by omega)).1]
        have hr4 := limbsVal_take_add4 rWin i4Nat (by omega)
        have hq04 := limbsVal_take_add4 qWin0 i4Nat (by omega)
        have hstep4 := submul1_step4_nat
          (rWin[i4Nat]'(by omega)) (rWin[i4Nat + 1]'(by omega))
          (rWin[i4Nat + 2]'(by omega)) (rWin[i4Nat + 3]'(by omega))
          qh bw4
          (qWin0[i4Nat]'(by omega)) (qWin0[i4Nat + 1]'(by omega))
          (qWin0[i4Nat + 2]'(by omega)) (qWin0[i4Nat + 3]'(by omega))
        dsimp only at hstep4
        simp only [hq0Eq, hq1Eq, hq2Eq, hq3Eq]
        have hpow : 2 ^ (64 * (i4Nat + 4)) = 2 ^ (64 * i4Nat) * 2 ^ (64 * 4) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        have hstep4' := congrArg (2 ^ (64 * i4Nat) * ·) hstep4
        simp only [Nat.mul_add, ← Nat.mul_assoc] at hstep4'
        rw [hr4, hq04, hpow, Nat.mul_add qh.toNat,
          show qh.toNat * (2 ^ (64 * i4Nat) * limbsVal [rWin[i4Nat]'(by omega),
            rWin[i4Nat + 1]'(by omega), rWin[i4Nat + 2]'(by omega),
            rWin[i4Nat + 3]'(by omega)]) =
            2 ^ (64 * i4Nat) * qh.toNat * limbsVal [rWin[i4Nat]'(by omega),
            rWin[i4Nat + 1]'(by omega), rWin[i4Nat + 2]'(by omega),
            rWin[i4Nat + 3]'(by omega)] by ac_rfl]
        omega
  · -- Exit 4× loop; enter 1× tail loop (safe from wrap since `nb ≤ 2^61`)
    have huleF : (BitVec.ofNat 64 i4Nat + 4#64).ule nb = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, hi4p4,
        ArrayCursorInv.toNat_ofNat_lt (by omega)]
      omega
    refine wp_jnz_false huleF ?_
    -- 2. 1× tail `submul_1` loop: state = (borrow, i)
    refine wp_loop_inv
      (fun (bi : Tup Val [i64, i64]) m1 =>
        ∃ (iNat : Nat) (qWin : List (BitVec 64)),
          iNat ≤ nb.toNat ∧ bi.2.1 = BitVec.ofNat 64 iNat ∧ qWin.length = nb.toNat ∧
          qWin.drop iNat = qWin0.drop iNat ∧
          limbsVal (qWin.take iNat) + qh.toNat * limbsVal (rWin.take iNat) =
            limbsVal (qWin0.take iNat) + 2 ^ (64 * iNat) * bi.1.toNat ∧
          (array64 qj qWin ⋆ array64 r rWin ⋆ Rframe) m1)
      (fun (bi : Tup Val [i64, i64]) _ => nb.toNat - bi.2.1.toNat)
      (fun J1 hJ1 => by
        step_jump; apply hJ1
        exact ⟨i4Nat, qWin4, hi4Le, rfl, hqW4L, hDrop4, hInv4, hm4⟩)
      ?_
    intro J1 ⟨bw1, i1Bv, ⟨⟩⟩ m1 ⟨i1Nat, qWin1, hi1Le, hi1Eq, hqW1L, hDrop1, hInv1, hm1⟩ hRec1
    dsimp only at hi1Eq; subst i1Bv
    have hi1Lt64 : i1Nat < 2 ^ 64 := Nat.lt_of_le_of_lt hi1Le nb.isLt
    have hi1ToNat : (BitVec.ofNat 64 i1Nat).toNat = i1Nat := ArrayCursorInv.toNat_ofNat_lt hi1Lt64
    step_pure
    by_cases hi1Lt : i1Nat < nb.toNat
    · have hultT : (BitVec.ofNat 64 i1Nat).ult nb = true := by
        rw [BitVec.ult, decide_eq_true_eq, hi1ToNat]; exact hi1Lt
      refine wp_jnz_true hultT ?_
      step_pure
      refine wp_load_rWin (i := i1Nat)
        (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hm1 ?_
      step_pure
      refine wp_load_qWin (i := i1Nat)
        (by dsimp only [Arg.val, qj]; rw [bv64_mul8_ofNat]) (by omega) hm1 ?_
      step_pure
      refine wp_store_qWin (i := i1Nat)
        (by dsimp only [Arg.val, qj]; rw [bv64_mul8_ofNat]) (by omega) hm1 ?_
      intro m1' hm1'
      step_pure; step_jump
      have hi1p1 : BitVec.ofNat 64 i1Nat + 1#64 = BitVec.ofNat 64 (i1Nat + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      have hq1Eq : qWin1[i1Nat]'(by omega) = qWin0[i1Nat]'(by omega) := by
        have h := congrArg (fun l => l[0]?) hDrop1
        simp [List.getElem?_drop, hqW1L, hqWin0Len, hi1Lt] at h
        exact h
      apply hRec1
      · dsimp only
        rw [hi1p1, ArrayCursorInv.toNat_ofNat_lt (by omega), hi1ToNat]
        omega
      · refine ⟨i1Nat + 1, qWin1.set i1Nat _, by omega, hi1p1, by simp [hqW1L], ?_, ?_, hm1'⟩
        · rw [List.drop_set_of_lt (by omega)]
          have := congrArg (List.drop 1) hDrop1
          simpa [List.drop_drop, Nat.add_comm] using this
        · have hstep1 := submul1_step1_nat (rWin[i1Nat]'(by omega)) qh bw1 (qWin0[i1Nat]'(by omega))
          dsimp only [Arg.val, Val, addcCarry, subbBorrow] at hInv1 hstep1 ⊢
          simp only [hq1Eq] at ⊢
          have hpow : 2 ^ (64 * (i1Nat + 1)) = 2 ^ (64 * i1Nat) * 2 ^ 64 := by
            rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
          have hstep1' := congrArg (2 ^ (64 * i1Nat) * ·) hstep1
          simp only [Nat.mul_add, ← Nat.mul_assoc] at hstep1'
          rw [limbsVal_take_set_succ qWin1 _ (by omega),
            limbsVal_take_succ (xs := rWin) (i := i1Nat) (by omega),
            limbsVal_take_succ (xs := qWin0) (i := i1Nat) (by omega),
            hpow, Nat.mul_add qh.toNat,
            show qh.toNat * (2 ^ (64 * i1Nat) * (rWin[i1Nat]'(by omega)).toNat) =
              2 ^ (64 * i1Nat) * (rWin[i1Nat]'(by omega)).toNat * qh.toNat by ac_rfl]
          omega
    · have hi1EqNb : i1Nat = nb.toNat := by omega
      subst hi1EqNb
      have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hi1ToNat]; omega
      refine wp_jnz_false hultF ?_
      have hSubEq :
          limbsVal qWin1 + qh.toNat * D = limbsVal qWin0 + 2 ^ (64 * nb.toNat) * bw1.toNat := by
        dsimp only at hInv1
        rw [List.take_of_length_le (by omega : qWin1.length ≤ nb.toNat),
          List.take_of_length_le (by omega : rWin.length ≤ nb.toNat),
          List.take_of_length_le (by omega : qWin0.length ≤ nb.toNat)] at hInv1
        exact hInv1
      have hUnewLt : limbsVal qWin1 < 2 ^ (64 * nb.toNat) := by
        simpa [hqW1L] using limbsVal_lt_pow qWin1
      -- 3. Conditional add-back join group (`qh_final`)
      let U := u_top.toNat * 2 ^ (64 * nb.toNat) + limbsVal qWin0
      refine LeanQbe.T.wp_join_group
        (fun (qhv : Tup Val [i64]) mA =>
          ∃ qFin : List (BitVec 64), qFin.length = nb.toNat ∧
            qhv.1.toNat = U / D ∧
            limbsVal qFin = U % D ∧ U % D < D ∧
            (array64 qj qFin ⋆ array64 r rWin ⋆ Rframe) mA)
        ?_ ?_
      · -- 4. Post-addback `if (j > 0)` join group -> jump to `Js`
        intro _ ⟨qhFin, ⟨⟩⟩ mA ⟨qFin, hqFinL, hqhFinEq, hqFinVal, hRemLt, hmA⟩
        have ⟨hqMidL, hqMidTk, hqMidWin, hqMidDr, hmMid⟩ := hReassemble qFin mA hqFinL hmA
        generalize hqMidDef : qLo ++ qFin ++ qHi = qMid at hqMidL hqMidTk hqMidWin hqMidDr hmMid
        clear hqMidDef
        step_pure
        refine LeanQbe.T.wp_join_group
          (fun (uq : Tup Val [i64, i64]) mF =>
            ∃ (qXs' : List (BitVec 64)) (hqLen' : qXs'.length = qXs.length),
              qXs'.take j.toNat = qXs.take j.toNat ∧
              qXs'.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) ∧
              (0 < j.toNat →
                uq.2.1 = q_lo ∧
                (qXs'[j.toNat + nb.toNat - 1]'(by omega)).toNat = U / D ∧
                uq.1.toNat * 2 ^ (64 * (nb.toNat - 1)) +
                  limbsVal ((qXs'.drop j.toNat).take (nb.toNat - 1)) = U % D ∧
                U % D < D) ∧
              (j.toNat = 0 →
                uq.2.1.toNat = U / D ∧
                limbsVal (qXs'.take nb.toNat) = U % D ∧
                U % D < D) ∧
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs ⋆ R) mF)
          ?_ ?_
        · intro _ ⟨ut', ql', ⟨⟩⟩ mF ⟨qXs', h1, h2, h3, h4, h5, hmF⟩
          step_pure; step_jump
          exact hNext qXs' ut' ql' mF h1 h2 h3 h4 h5 hmF
        · intro Jend hJend
          step_pure
          by_cases hjPos : 0 < j.toNat
          · have hgtT : (0#64 : BitVec 64).ult j = true := by
              rw [BitVec.ult, decide_eq_true_eq]; exact hjPos
            refine wp_jnz_true hgtT ?_
            step_pure
            have hjnb1Eq : j + nb - 1#64 = BitVec.ofNat 64 (j.toNat + nb.toNat - 1) :=
              bv64_add_sub_ofNat (by omega) (Nat.lt_of_le_of_lt hjNbLe na.isLt)
            refine wp_load_q (i := j.toNat + nb.toNat - 1)
              (by dsimp only [Arg.val]; rw [hjnb1Eq, bv64_mul8_ofNat]) (by omega) hmMid ?_
            step_pure
            refine wp_store_q (i := j.toNat + nb.toNat - 1)
              (by dsimp only [Arg.val]; rw [hjnb1Eq, bv64_mul8_ofNat]) (by omega) hmMid ?_
            intro mF hmF
            step_jump; apply hJend
            let qXs' := qMid.set (j.toNat + nb.toNat - 1) qhFin
            have ⟨htk', hdr', hremSplit⟩ :=
              submul_qmid_set_split (qhFin := qhFin) hnbGe2 (by omega)
                hqMidL hqFinL hqMidTk hqMidWin hqMidDr hqFinVal
            exact ⟨qXs', by simp [qXs', hqMidL], htk', hdr',
              fun _ => ⟨rfl, by simp [qXs', hqhFinEq], hremSplit, hRemLt⟩,
              fun h0 => by omega, hmF⟩
          · have hj0 : j.toNat = 0 := by omega
            have hgtF : (0#64 : BitVec 64).ult j = false := by
              rw [BitVec.ult, decide_eq_false_iff_not]; omega
            refine wp_jnz_false hgtF ?_
            step_jump; apply hJend
            have hqMidTkNb : qMid.take nb.toNat = qFin := by
              simpa [hj0] using hqMidWin
            exact ⟨qMid, hqMidL, hqMidTk, hqMidDr, fun h => by omega,
              fun _ => ⟨hqhFinEq, by rw [hqMidTkNb]; exact hqFinVal, hRemLt⟩, hmMid⟩
      · -- Entry of `if (borrow > u1)`
        intro Jadd hJadd
        step_pure
        by_cases hbwGt : u_top.ult bw1 = true
        · refine wp_jnz_true hbwGt ?_
          step_pure
          -- Pointer-walk `add_in_place` loop: state = (pd, pr, rem, c)
          refine wp_loop_inv
            (fun (st : Tup Val [i64, i64, i64, Ty.bool]) mP =>
              ∃ (kNat : Nat) (qAdd : List (BitVec 64)),
                kNat ≤ nb.toNat ∧
                st.1 = qj + BitVec.ofNat 64 (8 * kNat) ∧
                st.2.1 = r + BitVec.ofNat 64 (8 * kNat) ∧
                st.2.2.1 = BitVec.ofNat 64 (nb.toNat - kNat) ∧
                qAdd.length = nb.toNat ∧
                qAdd.drop kNat = qWin1.drop kNat ∧
                limbsVal (qAdd.take kNat) + (if st.2.2.2.1 then 1 else 0) * 2 ^ (64 * kNat) =
                  limbsVal (qWin1.take kNat) + limbsVal (rWin.take kNat) ∧
                (array64 qj qAdd ⋆ array64 r rWin ⋆ Rframe) mP)
            (fun (st : Tup Val [i64, i64, i64, Ty.bool]) _ => st.2.2.1.toNat)
            (fun Jp hJp => by
              step_jump; apply hJp
              refine ⟨0, qWin1, Nat.zero_le _, by simp [qj], by simp,
                by simp, hqW1L, rfl, by simp, hm1⟩)
            ?_
          intro Jp ⟨pd, pr, remBv, cBool, ⟨⟩⟩ mP
            ⟨kNat, qAdd, hkLe, hpdEq, hprEq, hremEq, hqAddL, hDropAdd, hInvAdd, hmP⟩ hRecP
          dsimp only at hpdEq hprEq hremEq; subst pd; subst pr; subst remBv
          have hremLt64 : nb.toNat - kNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) nb.isLt
          have hremToNat : (BitVec.ofNat 64 (nb.toNat - kNat)).toNat = nb.toNat - kNat :=
            ArrayCursorInv.toNat_ofNat_lt hremLt64
          step_pure
          by_cases hkLt : kNat < nb.toNat
          · have hgtT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (nb.toNat - kNat)) = true := by
              rw [BitVec.ult, decide_eq_true_eq, hremToNat]; change 0 < nb.toNat - kNat; omega
            refine wp_jnz_true hgtT ?_
            refine wp_load_qWin (i := kNat) rfl (by omega) hmP ?_
            refine wp_load_rWin (i := kNat) rfl (by omega) hmP ?_
            step_pure
            refine wp_store_qWin (i := kNat) rfl (by omega) hmP ?_
            intro mP' hmP'
            step_pure; step_jump
            have hsubRem : BitVec.ofNat 64 (nb.toNat - kNat) - 1#64 =
                BitVec.ofNat 64 (nb.toNat - (kNat + 1)) := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_ofNat_sub (by omega) hremLt64,
                show nb.toNat - kNat - 1 = nb.toNat - (kNat + 1) by omega]
            have hqAddElem : qAdd[kNat]'(by omega) = qWin1[kNat]'(by omega) := by
              have h := congrArg (fun l => l[0]?) hDropAdd
              simp [List.getElem?_drop, hqAddL, hqW1L, hkLt] at h
              exact h
            apply hRecP
            · dsimp only
              rw [hsubRem, ArrayCursorInv.toNat_ofNat_lt (by omega), hremToNat]
              omega
            · refine ⟨kNat + 1, qAdd.set kNat _, by omega,
                bv64_ptr_step8 qj kNat, bv64_ptr_step8 r kNat, hsubRem,
                by simp [hqAddL], ?_, ?_, hmP'⟩
              · rw [List.drop_set_of_lt (by omega)]
                have := congrArg (List.drop 1) hDropAdd
                simpa [List.drop_drop, Nat.add_comm] using this
              · have haddc := bv64_addc_eq (qWin1[kNat]'(by omega)) (rWin[kNat]'(by omega)) cBool
                have haddc' := congrArg (2 ^ (64 * kNat) * ·) haddc
                have hpow : 2 ^ (64 * (kNat + 1)) = 2 ^ (64 * kNat) * 2 ^ 64 := by
                  rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
                rw [limbsVal_take_set_succ qAdd _ (by omega),
                  limbsVal_take_succ (xs := qWin1) (i := kNat) (by omega),
                  limbsVal_take_succ (xs := rWin) (i := kNat) (by omega), hpow]
                dsimp only [Arg.val, Val] at hInvAdd ⊢
                rw [hqAddElem]
                dsimp only [addcCarry, subbBorrow]
                have hbc : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by
                  intro b; cases b <;> rfl
                rw [hbc] at hInvAdd
                simp only [Nat.mul_add, ← Nat.mul_assoc] at haddc'
                have hc1 : cBool.toNat * 2 ^ (64 * kNat) = 2 ^ (64 * kNat) * cBool.toNat :=
                  Nat.mul_comm _ _
                by_cases hc : 2 ^ 64 ≤ (qWin1[kNat]'(by omega)).toNat +
                    (rWin[kNat]'(by omega)).toNat + cBool.toNat
                · simp only [hc, decide_true, ↓reduceIte, Bool.toNat_true, Nat.one_mul,
                    Nat.mul_one] at haddc' ⊢
                  omega
                · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
                    Nat.zero_mul, Nat.mul_zero] at haddc' ⊢
                  omega
          · have hkEqNb : kNat = nb.toNat := by omega
            subst hkEqNb
            have hgtF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (nb.toNat - nb.toNat)) = false := by
              rw [BitVec.ult, decide_eq_false_iff_not, hremToNat]; omega
            refine wp_jnz_false hgtF ?_
            step_jump; apply hJadd
            have hAddEq : limbsVal qAdd + (if cBool then 1 else 0) * 2 ^ (64 * nb.toNat) =
                limbsVal qWin1 + D := by
              dsimp only at hInvAdd
              rw [List.take_of_length_le (by omega : qAdd.length ≤ nb.toNat),
                List.take_of_length_le (by omega : qWin1.length ≤ nb.toNat),
                List.take_of_length_le (by omega : rWin.length ≤ nb.toNat)] at hInvAdd
              exact hInvAdd
            have hUaddLt : limbsVal qAdd < 2 ^ (64 * nb.toNat) := by
              simpa [hqAddL] using limbsVal_lt_pow qAdd
            have ⟨hq1Eq, hremEq, _⟩ :=
              (divmod_qstep_exact hDpos hDlt hUnewLt hUaddLt hqBounds hSubEq hAddEq).1 hbwGt
            refine ⟨qAdd, hqAddL, hq1Eq, hremEq, Nat.mod_lt U hDpos, hmP⟩
        · have hbwLe : u_top.ult bw1 = false := Bool.eq_false_iff.mpr hbwGt
          refine wp_jnz_false hbwLe ?_
          step_jump; apply hJadd
          have ⟨hqEq, hremEq⟩ :=
            submul_no_addback hDpos hDlt hUnewLt hqBounds hSubEq hbwLe
          exact ⟨qWin1, hqW1L, hqEq, hremEq, Nat.mod_lt U hDpos, hm1⟩

/-! ## 4. Outer `j`-Loop (`divmodNb2JLoop_wp`) & Full `nb ≥ 2` Entry (`divmodNb2_wp`) -/

private theorem divmod_d0_cond_step {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qh d0 rh uNext : BitVec 64}
    {Jbody : Cont []} {eSkip : Expr Val Cont []}
    (hBody : (rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) ||
        ((BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) &&
          uNext.ult (qh * d0))) = true → Jbody () m)
    (hSkip : (rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) ||
        ((BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) &&
          uNext.ult (qh * d0))) = false → wp Γ Q X eSkip m) :
    let pLo := qh * d0
    let pHi := BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
          (Arg.var pHi, Arg.var rh, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Jbody ())
          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var pHi, Arg.var rh, ())) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
                  (Arg.var pLo, Arg.var uNext, ())) fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.jump Jbody ()) eSkip)
              eSkip)) m := by
  dsimp only
  step_pure
  by_cases h1 : rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) = true
  · refine wp_jnz_true h1 ?_; step_jump; exact hBody (by simp [h1])
  · have h1F : rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) = false :=
      Bool.eq_false_iff.mpr h1
    refine wp_jnz_false h1F ?_; step_pure
    by_cases h2 : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) = true
    · refine wp_jnz_true h2 ?_; step_pure
      by_cases h3 : uNext.ult (qh * d0) = true
      · refine wp_jnz_true h3 ?_; step_jump; exact hBody (by simp [h1F, h2, h3])
      · have h3F : uNext.ult (qh * d0) = false := Bool.eq_false_iff.mpr h3
        refine wp_jnz_false h3F ?_; exact hSkip (by simp [h1F, h2, h3F])
    · have h2F : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) = false :=
        Bool.eq_false_iff.mpr h2
      refine wp_jnz_false h2F ?_; exact hSkip (by simp [h1F, h2F])

private theorem jloop_pos_step_arith {q1 qCur qXs' : List (BitVec 64)}
    {na nb jNat j' aVal s D U : Nat} {u_top' : BitVec 64}
    (hnbGe2 : 2 ≤ nb) (hnbLeNa : nb ≤ na) (hjLe : jNat ≤ na - nb + 1)
    (hjPos : 0 < jNat) (hj'Def : j' = jNat - 1) (hj'Pos : 0 < j')
    (hnq : na ≤ q1.length) (hqL : qCur.length = q1.length) (hqLen' : qXs'.length = qCur.length)
    (hqPreEq : qCur.take j' = q1.take j')
    (hTk' : qXs'.take j' = qCur.take j')
    (hDr' : qXs'.drop (j' + nb) = qCur.drop (j' + nb))
    (hMainEq : aVal * 2 ^ s =
      (limbsVal ((qCur.drop (jNat + nb - 1)).take (na - nb + 1 - jNat)) * 2 ^ 64 * D + U) *
        2 ^ (64 * j') + limbsVal (q1.take j'))
    (hqhStore : (qXs'[j' + nb - 1]'(by omega)).toNat = U / D)
    (hRemSplit : u_top'.toNat * 2 ^ (64 * (nb - 1)) +
      limbsVal ((qXs'.drop j').take (nb - 1)) = U % D)
    (hRemLt : U % D < D) :
    qXs'.take (j' - 1) = q1.take (j' - 1) ∧
    u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb) < 2 ^ 64 * D ∧
    aVal * 2 ^ s =
      (limbsVal ((qXs'.drop (j' + nb - 1)).take (na - nb + 1 - j')) * 2 ^ 64 * D +
        (u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb))) *
        2 ^ (64 * (j' - 1)) + limbsVal (q1.take (j' - 1)) := by
  have hTkPrev : qXs'.take (j' - 1) = q1.take (j' - 1) := by
    have h1 := congrArg (List.take (j' - 1)) hTk'
    have h2 := congrArg (List.take (j' - 1)) hqPreEq
    simp only [List.take_take, Nat.min_eq_left (by omega : j' - 1 ≤ j')] at h1 h2
    exact h1.trans h2
  have hPrevElem : qXs'[j' - 1]'(by omega) = q1[j' - 1]'(by omega) := by
    have h1 := congrArg (fun l => l[j' - 1]?) hTk'
    have h2 := congrArg (fun l => l[j' - 1]?) hqPreEq
    simp [hqLen', hqL, show j' - 1 < j' by omega, show j' - 1 < q1.length by omega] at h1 h2
    exact h1.trans h2
  have hUnextEq : u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb) =
      (U % D) * 2 ^ 64 + (q1[j' - 1]'(by omega)).toNat := by
    have hsp := limbsVal_slice_split qXs' (j' - 1) 1 nb (by omega) (by omega)
    rw [show j' - 1 + 1 = j' by omega, Nat.mul_one] at hsp
    have h1 : limbsVal ((qXs'.drop (j' - 1)).take 1) = (q1[j' - 1]'(by omega)).toNat := by
      rw [list_take_succ_append (by simp; omega)]; simp [hPrevElem]
    have hpow : 2 ^ (64 * nb) = 2 ^ (64 * (nb - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hsp, h1, hpow, ← hRemSplit, Nat.add_mul, Nat.mul_assoc u_top'.toNat,
      Nat.mul_comm (2 ^ 64) (limbsVal _)]
    omega
  have hUnextLt : u_top'.toNat * 2 ^ (64 * nb) +
      limbsVal ((qXs'.drop (j' - 1)).take nb) < 2 ^ 64 * D := by
    rw [hUnextEq]
    have hq1Lt := (q1[j' - 1]'(by omega)).isLt
    have hm : (U % D + 1) * 2 ^ 64 ≤ D * 2 ^ 64 := Nat.mul_le_mul_right _ hRemLt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D] at hm; omega
  have hQhiStep :
      limbsVal ((qXs'.drop (j' + nb - 1)).take (na - nb + 1 - j')) =
      U / D + 2 ^ 64 * limbsVal ((qCur.drop (jNat + nb - 1)).take (na - nb + 1 - jNat)) := by
    have hsp := limbsVal_slice_split qXs' (j' + nb - 1) 1 (na - nb + 1 - j') (by omega) (by omega)
    have hDr'2 : qXs'.drop (j' + nb) = qCur.drop (jNat + nb - 1) := by
      rw [hDr', show j' + nb = jNat + nb - 1 by omega]
    rw [show j' + nb - 1 + 1 = j' + nb by omega,
      show na - nb + 1 - j' - 1 = na - nb + 1 - jNat by omega, Nat.mul_one, hDr'2] at hsp
    have h0 : limbsVal ((qXs'.drop (j' + nb - 1)).take 1) = U / D := by
      rw [list_take_succ_append (by simp; omega)]; simp [hqhStore]
    rw [h0] at hsp; exact hsp
  refine ⟨hTkPrev, hUnextLt, ?_⟩
  have hdm : D * (U / D) + U % D = U := Nat.div_add_mod U D
  rw [Nat.mul_comm D] at hdm
  have hq1Split := limbsVal_take_succ (xs := q1) (i := j' - 1) (by omega)
  rw [show j' - 1 + 1 = j' by omega] at hq1Split
  have hpow : 2 ^ (64 * j') = 2 ^ 64 * 2 ^ (64 * (j' - 1)) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  rw [hMainEq, hq1Split, hQhiStep, hUnextEq, hpow]
  simp only [Nat.add_mul, ← Nat.mul_assoc]
  have h1 : limbsVal ((qCur.drop (jNat + nb - 1)).take (na - nb + 1 - jNat)) *
      2 ^ 64 * D * 2 ^ 64 * 2 ^ (64 * (j' - 1)) =
      2 ^ 64 * limbsVal ((qCur.drop (jNat + nb - 1)).take (na - nb + 1 - jNat)) *
      2 ^ 64 * D * 2 ^ (64 * (j' - 1)) := by ac_rfl
  have h2 : U * 2 ^ 64 * 2 ^ (64 * (j' - 1)) =
      (U / D * D + U % D) * 2 ^ 64 * 2 ^ (64 * (j' - 1)) := by rw [hdm]
  simp only [Nat.add_mul] at h2
  have h3 : U / D * D * 2 ^ 64 * 2 ^ (64 * (j' - 1)) =
      U / D * 2 ^ 64 * D * 2 ^ (64 * (j' - 1)) := by ac_rfl
  have h4 : (q1[j' - 1]'(by omega)).toNat * 2 ^ (64 * (j' - 1)) =
      2 ^ (64 * (j' - 1)) * (q1[j' - 1]'(by omega)).toNat := Nat.mul_comm _ _
  omega

private theorem jloop_U_bounds2 {qCur : List (BitVec 64)} {u1 : BitVec 64} {j' nb : Nat}
    (hnbGe2 : 2 ≤ nb) (hjNb : j' + nb ≤ qCur.length) :
    let u0 := qCur[j' + nb - 1]'(by omega)
    let uNext := qCur[j' + nb - 2]'(by omega)
    let U := u1.toNat * 2 ^ (64 * nb) + limbsVal ((qCur.drop j').take nb)
    ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat) * 2 ^ (64 * (nb - 2)) ≤ U ∧
    U < ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat + 1) * 2 ^ (64 * (nb - 2)) := by
  dsimp only
  let u0 := qCur[j' + nb - 1]'(by omega)
  let uNext := qCur[j' + nb - 2]'(by omega)
  have hsp1 := limbsVal_slice_split qCur j' (nb - 1) nb (by omega) (by omega)
  rw [show nb - (nb - 1) = 1 by omega] at hsp1
  have htop : limbsVal ((qCur.drop (j' + (nb - 1))).take 1) = u0.toNat := by
    rw [list_take_succ_append (by simp; omega)]
    simp [u0, show j' + (nb - 1) = j' + nb - 1 by omega]
  have hsp2 := limbsVal_slice_split qCur j' (nb - 2) (nb - 1) (by omega) (by omega)
  rw [show nb - 1 - (nb - 2) = 1 by omega] at hsp2
  have hnxt : limbsVal ((qCur.drop (j' + (nb - 2))).take 1) = uNext.toNat := by
    rw [list_take_succ_append (by simp; omega)]
    simp [uNext, show j' + (nb - 2) = j' + nb - 2 by omega]
  have hloLt : limbsVal ((qCur.drop j').take (nb - 2)) < 2 ^ (64 * (nb - 2)) := by
    simpa [List.length_take_of_le (by simp; omega : nb - 2 ≤ (qCur.drop j').length)] using
      limbsVal_lt_pow ((qCur.drop j').take (nb - 2))
  have hp1 : 2 ^ (64 * nb) = 2 ^ 64 * 2 ^ 64 * 2 ^ (64 * (nb - 2)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hp2 : 2 ^ (64 * (nb - 1)) = 2 ^ 64 * 2 ^ (64 * (nb - 2)) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  rw [htop] at hsp1; rw [hnxt] at hsp2
  rw [hsp1, hsp2, hp1, hp2]
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
  have hm1 : 2 ^ 64 * 2 ^ (64 * (nb - 2)) * u0.toNat =
      u0.toNat * 2 ^ 64 * 2 ^ (64 * (nb - 2)) := by ac_rfl
  have hm2 : 2 ^ (64 * (nb - 2)) * uNext.toNat =
      uNext.toNat * 2 ^ (64 * (nb - 2)) := Nat.mul_comm _ _
  dsimp only [u0, uNext] at hm1 hm2 ⊢
  omega

public theorem divmodNb2JLoop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv u_top0 d0 j0 : BitVec 64}
    {aXs bXs q1 rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLeNa : nb.toNat ≤ na.toNat)
    (hsLt64 : s.toNat < 64)
    (hnq : na.toNat ≤ q1.length) (hnr : nb.toNat ≤ rXs.length)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hd1Ge : 2 ^ 63 ≤ d1.toNat)
    (hinv : inv21Spec d1 inv)
    (hD_eq : limbsVal (rXs.take nb.toNat) = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat)
    (hd1Top : rXs[nb.toNat - 1]'(by omega) = d1)
    (hd0Sub : rXs[nb.toNat - 2]'(by omega) = d0)
    (huTopLt : u_top0.toNat * 2 ^ (64 * nb.toNat) +
        limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) <
      2 ^ 64 * limbsVal (rXs.take nb.toNat))
    (hNormA : u_top0.toNat * 2 ^ (64 * na.toNat) + limbsVal (q1.take na.toNat) =
      limbsVal (aXs.take na.toNat) * 2 ^ s.toNat)
    (hj0Eq : j0 = BitVec.ofNat 64 (na.toNat - nb.toNat + 1))
    (hnbMax : nb.toNat ≤ 2 ^ 61) (hnaMax : na.toNat ≤ 2 ^ 61)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q q1 ⋆ array64 r rXs ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = q1.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodNb2JLoopExpr na nb q r s d1 inv u_top0 d0 j0) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  let D := limbsVal (rXs.take nb.toNat)
  have hDpos : 0 < D := by
    rw [show D = bVal * 2 ^ s.toNat from hD_eq]; exact Nat.mul_pos hbPos (Nat.two_pow_pos _)
  have hD_bounds1 : d1.toNat * 2 ^ (64 * (nb.toNat - 1)) ≤ D ∧
      D < (d1.toNat + 1) * 2 ^ (64 * (nb.toNat - 1)) := by
    have hsp := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ nb.toNat), hd1Top] at hsp
    have hloLt := limbsVal_take_lt_pow rXs (nb.toNat - 1)
    dsimp only [D]; rw [hsp, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]
    omega
  have hD_bounds2 : (d1.toNat * 2 ^ 64 + d0.toNat) * 2 ^ (64 * (nb.toNat - 2)) ≤ D ∧
      D < (d1.toNat * 2 ^ 64 + d0.toNat + 1) * 2 ^ (64 * (nb.toNat - 2)) := by
    have hsp1 := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ nb.toNat), hd1Top] at hsp1
    have hsp2 := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 2) (by omega)
    rw [show nb.toNat - 2 + 1 = nb.toNat - 1 by omega, hd0Sub] at hsp2
    have hloLt := limbsVal_take_lt_pow rXs (nb.toNat - 2)
    have hpow : 2 ^ (64 * (nb.toNat - 1)) = 2 ^ 64 * 2 ^ (64 * (nb.toNat - 2)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    dsimp only [D]
    rw [hsp1, hsp2, hpow]
    simp only [Nat.add_mul, Nat.one_mul]
    have hm1 : 2 ^ 64 * 2 ^ (64 * (nb.toNat - 2)) * d1.toNat =
        d1.toNat * 2 ^ 64 * 2 ^ (64 * (nb.toNat - 2)) := by ac_rfl
    have hm2 : 2 ^ (64 * (nb.toNat - 2)) * d0.toNat = d0.toNat * 2 ^ (64 * (nb.toNat - 2)) :=
      Nat.mul_comm _ _
    omega
  unfold divmodNb2JLoopExpr
  -- Loop invariant on `(u_top, q_lo, j)`
  refine wp_loop_inv
    (fun (st : Tup Val [i64, i64, i64]) mJ =>
      ∃ (jNat : Nat) (qCur : List (BitVec 64)),
        jNat ≤ na.toNat - nb.toNat + 1 ∧
        st.2.2.1 = BitVec.ofNat 64 jNat ∧
        qCur.length = q1.length ∧
        (0 < jNat →
          qCur.take (jNat - 1) = q1.take (jNat - 1) ∧
          st.1.toNat * 2 ^ (64 * nb.toNat) +
            limbsVal ((qCur.drop (jNat - 1)).take nb.toNat) < 2 ^ 64 * D ∧
          aVal * 2 ^ s.toNat =
            (limbsVal ((qCur.drop (jNat + nb.toNat - 1)).take (na.toNat - nb.toNat + 1 - jNat)) *
                2 ^ 64 * D +
              (st.1.toNat * 2 ^ (64 * nb.toNat) +
                limbsVal ((qCur.drop (jNat - 1)).take nb.toNat))) *
              2 ^ (64 * (jNat - 1)) +
            limbsVal (q1.take (jNat - 1))) ∧
        (jNat = 0 →
          limbsVal (qCur.take nb.toNat) < D ∧
          aVal * 2 ^ s.toNat =
            (st.2.1.toNat +
              2 ^ 64 * limbsVal ((qCur.drop nb.toNat).take (na.toNat - nb.toNat))) * D +
            limbsVal (qCur.take nb.toNat)) ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mJ)
    (fun (st : Tup Val [i64, i64, i64]) _ => st.2.2.1.toNat)
    (fun Jloop hJloop => by
      step_jump; apply hJloop
      refine ⟨na.toNat - nb.toNat + 1, q1, le_refl _, hj0Eq, rfl,
        fun _ => ⟨rfl, huTopLt, ?_⟩, fun h0 => by omega, hm⟩
      simp only [Nat.sub_self, List.take_zero, limbsVal_nil, Nat.zero_mul, Nat.zero_add,
        Nat.add_sub_cancel]
      have hsp := limbsVal_slice_split q1 0 (na.toNat - nb.toNat) na.toNat (by omega) (by omega)
      simp only [List.drop_zero, Nat.zero_add,
        show na.toNat - (na.toNat - nb.toNat) = nb.toNat by omega] at hsp
      have hpow : 2 ^ (64 * na.toNat) = 2 ^ (64 * nb.toNat) * 2 ^ (64 * (na.toNat - nb.toNat)) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      rw [← hNormA, hsp, hpow, Nat.add_mul, Nat.mul_assoc u_top0.toNat,
        Nat.mul_comm (2 ^ (64 * (na.toNat - nb.toNat))), Nat.add_comm (limbsVal (q1.take _))]
      omega)
    ?_
  intro Jloop ⟨u1, q_lo, jBv, ⟨⟩⟩ mJ ⟨jNat, qCur, hjLe, hjEq, hqL, hPosInv, hZeroInv, hmJ⟩ hRecJ
  dsimp only at hjEq; subst jBv
  have hjLt64 : jNat < 2 ^ 64 := by omega
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat := ArrayCursorInv.toNat_ofNat_lt hjLt64
  step_pure
  by_cases hjPos : 0 < jNat
  · have hgtT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 jNat) = true := by
      rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hjPos
    refine wp_jnz_true hgtT ?_
    let j' := jNat - 1
    have hj'Eq : BitVec.ofNat 64 jNat - 1#64 = BitVec.ofNat 64 j' := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_ofNat_sub hjPos hjLt64]
    have hj'ToNat : (BitVec.ofNat 64 j').toNat = j' := ArrayCursorInv.toNat_ofNat_lt (by omega)
    have ⟨hqPreEq, hUltBD, hMainEq⟩ := hPosInv hjPos
    let U_lo := limbsVal ((qCur.drop j').take nb.toNat)
    let U := u1.toNat * 2 ^ (64 * nb.toNat) + U_lo
    dsimp only at hUltBD hMainEq
    change qCur.take j' = q1.take j' at hqPreEq
    change U < 2 ^ 64 * D at hUltBD
    change aVal * 2 ^ s.toNat =
      (limbsVal ((qCur.drop (jNat + nb.toNat - 1)).take (na.toNat - nb.toNat + 1 - jNat)) *
        2 ^ 64 * D + U) * 2 ^ (64 * j') + limbsVal (q1.take j') at hMainEq
    step_pure
    have hj'nb1Eq :
        BitVec.ofNat 64 jNat - 1#64 + nb - 1#64 = BitVec.ofNat 64 (j' + nb.toNat - 1) := by
      rw [hj'Eq]
      simpa only [hj'ToNat] using bv64_add_sub_ofNat (x := BitVec.ofNat 64 j') (y := nb) (c := 1)
        (by rw [hj'ToNat]; omega) (by rw [hj'ToNat]; omega)
    refine wp_load_q (i := j' + nb.toNat - 1)
      (by dsimp only [Arg.val]; rw [hj'nb1Eq, bv64_mul8_ofNat]) (by omega) hmJ ?_
    let u0 := qCur[j' + nb.toNat - 1]'(by omega)
    -- Join group for trial quotient `qh`
    refine LeanQbe.T.wp_join_group
      (fun (qhv : Tup Val [i64]) mQ => mQ = mJ ∧ U / D ≤ qhv.1.toNat ∧ qhv.1.toNat ≤ U / D + 1)
      ?_ ?_
    · intro _ ⟨qh, ⟨⟩⟩ mQ ⟨hmQ, hqLb, hqUb⟩
      subst mQ; dsimp only at hqLb hqUb
      simp only [Blocks.get]
      -- Handoff to `divmodNb2Submul_wp`!
      have hjNbLe' : (BitVec.ofNat 64 jNat - 1#64).toNat + nb.toNat ≤ na.toNat := by
        rw [hj'Eq, hj'ToNat]; dsimp only [j']; omega
      refine divmodNb2Submul_wp (Js := (Jloop, ())) (j_old := BitVec.ofNat 64 jNat)
        (j := BitVec.ofNat 64 jNat - 1#64)
        hnbGe2 hjNbLe' hnbMax (by omega) hnr hDpos
        (by rw [hj'Eq, hj'ToNat]; exact ⟨hqLb, hqUb⟩) hmJ
        (fun qXs' u_top' q_lo' m' hqLen' hTk' hDr' hPos' hZero' hm' => ?_)
      simp only [hj'Eq, hj'ToNat] at hTk' hDr' hPos' hZero'
      apply hRecJ
      · dsimp only; rw [hj'Eq, hj'ToNat, hjToNat]; omega
      · refine ⟨j', qXs', by omega, hj'Eq, hqLen'.trans hqL, ?_, ?_, hm'⟩
        · intro hj'Pos
          have ⟨_, hqhStore, hRemSplit, hRemLt⟩ := hPos' hj'Pos
          change (qXs'[j' + nb.toNat - 1]'(by omega)).toNat = U / D at hqhStore
          change u_top'.toNat * 2 ^ (64 * (nb.toNat - 1)) +
              limbsVal ((qXs'.drop j').take (nb.toNat - 1)) = U % D at hRemSplit
          change U % D < D at hRemLt
          exact jloop_pos_step_arith hnbGe2 hnbLeNa hjLe hjPos rfl hj'Pos hnq hqL hqLen'
            hqPreEq hTk' hDr' hMainEq hqhStore hRemSplit hRemLt
        · intro hj'0
          have ⟨hqlEq, hRemEq, hRemLt⟩ := hZero' hj'0
          change q_lo'.toNat = U / D at hqlEq
          change limbsVal (qXs'.take nb.toNat) = U % D at hRemEq
          change U % D < D at hRemLt
          refine ⟨by rw [hRemEq]; exact hRemLt, ?_⟩
          dsimp only
          have hdm : D * (U / D) + U % D = U := Nat.div_add_mod U D
          rw [Nat.mul_comm D] at hdm
          have hDr0 : qXs'.drop nb.toNat = qCur.drop nb.toNat := by simpa [hj'0] using hDr'
          have hjNat1 : jNat = 1 := by omega
          rw [hjNat1, hj'0] at hMainEq
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, limbsVal_take_zero, Nat.add_zero,
            show 1 + nb.toNat - 1 = nb.toNat by omega,
            show na.toNat - nb.toNat + 1 - 1 = na.toNat - nb.toNat by omega] at hMainEq
          rw [hMainEq, hDr0, hqlEq, hRemEq, Nat.add_mul,
            show 2 ^ 64 * limbsVal ((qCur.drop nb.toNat).take (na.toNat - nb.toNat)) * D =
              limbsVal ((qCur.drop nb.toNat).take (na.toNat - nb.toNat)) * 2 ^ 64 * D by ac_rfl]
          omega
    · -- Trial quotient computation: `if (u1 >= d1)` vs `div21 + d0 check`
      intro Jqh hJqh
      step_pure
      by_cases hu1Ge : d1.ule u1 = true
      · refine wp_jnz_true hu1Ge ?_
        step_jump; apply hJqh
        have hge : d1.toNat ≤ u1.toNat := by rwa [BitVec.ule, decide_eq_true_eq] at hu1Ge
        have hU_lo : u1.toNat * 2 ^ (64 * nb.toNat) ≤ U := Nat.le_add_right _ _
        have htb := trial_q_bounds_u1_ge hnbGe2 hd1Ge hD_bounds1.1 hD_bounds1.2 hU_lo hUltBD hge
        exact ⟨rfl, htb.1, htb.2⟩
      · have hu1Lt : d1.ule u1 = false := Bool.eq_false_iff.mpr hu1Ge
        have hu1LtNat : u1.toNat < d1.toNat := by
          rw [BitVec.ule, decide_eq_false_iff_not] at hu1Lt; omega
        refine wp_jnz_false hu1Lt ?_
        step_pure
        let ql0 := inv * u1
        let qh0 := BitVec.ofNat 64 (inv.toNat * u1.toNat / 2 ^ 64)
        let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
        let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
        let qh1 := qh0 + u1 + BitVec.ofNat 64 c0.toNat
        let qh2 := qh1 + 1#64
        let r0 := u0 - qh2 * d1
        let qh3_val := if ql.ult r0 then qh2 - 1#64 else qh2
        let r1_val := if ql.ult r0 then r0 + d1 else r0
        let qh4_val := if d1.ule r1_val then qh3_val + 1#64 else qh3_val
        let r2_val := if d1.ule r1_val then r1_val - d1 else r1_val
        have hd21 : qh4_val.toNat * d1.toNat + r2_val.toNat = u1.toNat * 2 ^ 64 + u0.toNat ∧
            r2_val.toNat < d1.toNat := by
          have h := div21_spec hd1Ge hu1LtNat hinv (u0 := u0)
          dsimp only at h
          change (let (qh3, r1) := if ql.ult r0 = true then (qh2 - 1#64, r0 + d1) else (qh2, r0)
            let (qh4, r2) := if d1.ule r1 = true then (qh3 + 1#64, r1 - d1) else (qh3, r1)
            qh4.toNat * d1.toNat + r2.toNat = u1.toNat * 2 ^ 64 + u0.toNat ∧
            r2.toNat < d1.toNat) at h
          cases h1 : ql.ult r0 <;>
            simp only [qh4_val, r2_val, qh3_val, r1_val, h1, ↓reduceIte,
              Bool.false_eq_true] at h ⊢ <;>
            (cases h2 : d1.ule _ <;>
              simp only [h2, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> exact h)
        -- First div21 branch: `if (rh > ql)`
        refine LeanQbe.T.wp_join_group
          (fun (p : Tup Val [i64, i64]) m1 => m1 = mJ ∧ p.1 = qh3_val ∧ p.2.1 = r1_val)
          ?_ ?_
        · intro _ ⟨qh3, r1, ⟨⟩⟩ m1 ⟨hm1, hqh3, hr1⟩
          subst m1; dsimp only at hqh3 hr1; subst qh3; subst r1
          -- Second div21 branch: `if (rh >= d1)`
          refine LeanQbe.T.wp_join_group
            (fun (p2 : Tup Val [i64, i64]) m2 => m2 = mJ ∧ p2.1 = qh4_val ∧ p2.2.1 = r2_val)
            ?_ ?_
          · intro _ ⟨qh4, r2, ⟨⟩⟩ m2 ⟨hm2, hqh4, hr2⟩
            subst m2; dsimp only at hqh4 hr2; subst qh4; subst r2
            step_pure
            have hj'nb2Eq : BitVec.ofNat 64 jNat - 1#64 + nb - 2#64 =
                BitVec.ofNat 64 (j' + nb.toNat - 2) := by
              rw [hj'Eq]
              simpa only [hj'ToNat] using
                bv64_add_sub_ofNat (x := BitVec.ofNat 64 j') (y := nb) (c := 2)
                  (by rw [hj'ToNat]; omega) (by rw [hj'ToNat]; omega)
            refine wp_load_q (i := j' + nb.toNat - 2)
              (by dsimp only [Arg.val]; rw [hj'nb2Eq, bv64_mul8_ofNat]) (by omega) hmJ ?_
            let uNext := qCur[j' + nb.toNat - 2]'(by omega)
            have hU_bounds2 := jloop_U_bounds2 (qCur := qCur) (u1 := u1) (j' := j')
              (nb := nb.toNat) hnbGe2 (by omega)
            have htrial := trial_q_bounds_div21_d0 hd1Ge hd21 hD_bounds2.1 hD_bounds2.2
              hU_bounds2.1 hU_bounds2.2
            dsimp only at htrial
            let cond1 := r2_val.ult (BitVec.ofNat 64 (qh4_val.toNat * d0.toNat / 2 ^ 64)) ||
              ((BitVec.ofNat 64 (qh4_val.toNat * d0.toNat / 2 ^ 64) == r2_val) &&
                uNext.ult (qh4_val * d0))
            let qh1' := qh4_val - 1#64
            let rh2 := r2_val + d1
            let cond2 := rh2.ult (BitVec.ofNat 64 (qh1'.toNat * d0.toNat / 2 ^ 64)) ||
              ((BitVec.ofNat 64 (qh1'.toNat * d0.toNat / 2 ^ 64) == rh2) &&
                uNext.ult (qh1' * d0))
            let qhFin :=
              if cond1 then
                (if d1.ule rh2 then (if cond2 then qh1' - 1#64 else qh1') else qh1')
              else qh4_val
            step_pure
            -- Outer `if (cond1)` join group (`qh, p_lo, p_hi`) -> jumps to `Jqh`
            refine LeanQbe.T.wp_join_group
              (fun (qv : Tup Val [i64, i64, i64]) m3 => m3 = mJ ∧ qv.1 = qhFin)
              ?_ ?_
            · intro _ ⟨qf, _, _, ⟨⟩⟩ m3 ⟨hm3, hqf⟩
              subst m3; dsimp only at hqf; subst qf
              step_pure; step_jump
              exact hJqh (qhFin, ()) mJ ⟨rfl, htrial.1, htrial.2⟩
            · intro Jc1Out hJc1Out
              refine LeanQbe.T.wp_join_group
                (fun (_ : Tup Val []) m3 => m3 = mJ ∧ cond1 = true)
                ?_ ?_
              · intro _ ⟨⟩ m3 ⟨hm3, hc1T⟩
                subst m3; step_pure
                refine LeanQbe.T.wp_join_group
                  (fun (qv1 : Tup Val [i64, i64, i64]) m3' => m3' = mJ ∧ qv1.1 = qhFin)
                  ?_ ?_
                · intro _ ⟨qf1, pl1, ph1, ⟨⟩⟩ m3' ⟨hm3', hqf1⟩
                  subst m3'; dsimp only at hqf1; subst qf1
                  step_pure; step_jump
                  exact hJc1Out (qhFin, pl1, ph1, ()) mJ ⟨rfl, rfl⟩
                · intro JwrapOut hJwrapOut
                  by_cases hwrap : d1.ule rh2 = true
                  · refine wp_jnz_true hwrap ?_
                    step_pure
                    refine LeanQbe.T.wp_join_group
                      (fun (qv2 : Tup Val [i64]) m4 => m4 = mJ ∧ qv2.1 = qhFin)
                      ?_ ?_
                    · intro _ ⟨qf2, ⟨⟩⟩ m4 ⟨hm4, hqf2⟩
                      subst m4; dsimp only at hqf2; subst qf2
                      step_pure; step_jump
                      exact hJwrapOut (qhFin, qh1' * d0,
                        BitVec.ofNat 64 (qh1'.toNat * d0.toNat / 2 ^ 64), ())
                        mJ ⟨rfl, rfl⟩
                    · intro Jc2Out hJc2Out
                      refine LeanQbe.T.wp_join_group
                        (fun (_ : Tup Val []) m4 => m4 = mJ ∧ cond2 = true)
                        ?_ ?_
                      · intro _ ⟨⟩ m4 ⟨hm4, hc2T⟩
                        subst m4; step_pure; step_jump
                        apply hJc2Out
                        refine ⟨rfl, ?_⟩
                        simp [qhFin, hc1T, hwrap, hc2T, qh1']
                      · intro Jc2Body hJc2Body
                        refine divmod_d0_cond_step (Jbody := Jc2Body)
                          (fun hc2T => hJc2Body () mJ ⟨rfl, hc2T⟩)
                          (fun hc2F => by
                            step_jump
                            refine hJc2Out (qh1', ()) mJ ⟨rfl, ?_⟩
                            simp only [qhFin, cond2, rh2, qh1', uNext, hc1T, hwrap, hc2F,
                              Bool.false_eq_true, ↓reduceIte])
                  · have hwrapF : d1.ule rh2 = false := Bool.eq_false_iff.mpr hwrap
                    refine wp_jnz_false hwrapF ?_
                    step_jump; apply hJwrapOut
                    refine ⟨rfl, ?_⟩
                    simp [qhFin, hc1T, hwrapF, qh1']
              · intro Jc1Body hJc1Body
                refine divmod_d0_cond_step (Jbody := Jc1Body)
                  (fun hc1T => hJc1Body () mJ ⟨rfl, hc1T⟩)
                  (fun hc1F => by
                    step_jump
                    refine hJc1Out (qh4_val, qh4_val * d0,
                      BitVec.ofNat 64 (qh4_val.toNat * d0.toNat / 2 ^ 64), ())
                      mJ ⟨rfl, ?_⟩
                    simp only [qhFin, cond1, uNext, hc1F, Bool.false_eq_true, ↓reduceIte])
          · intro Jd2 hJd2
            step_pure
            by_cases h2 : d1.ule r1_val = true
            · refine wp_jnz_true h2 ?_; step_pure; step_jump
              exact hJd2 (qh3_val + 1#64, r1_val - d1, ()) mJ
                ⟨rfl, by simp [qh4_val, h2], by simp [r2_val, h2]⟩
            · have h2F : d1.ule r1_val = false := Bool.eq_false_iff.mpr h2
              refine wp_jnz_false h2F ?_; step_jump
              exact hJd2 (qh3_val, r1_val, ()) mJ
                ⟨rfl, by simp [qh4_val, h2F], by simp [r2_val, h2F]⟩
        · intro Jd1 hJd1
          step_pure
          by_cases h1 : ql.ult r0 = true
          · refine wp_jnz_true h1 ?_; step_pure; step_jump
            exact hJd1 (qh2 - 1#64, r0 + d1, ()) mJ
              ⟨rfl, by simp [qh3_val, h1], by simp [r1_val, h1]⟩
          · have h1F : ql.ult r0 = false := Bool.eq_false_iff.mpr h1
            refine wp_jnz_false h1F ?_; step_jump
            exact hJd1 (qh2, r0, ()) mJ ⟨rfl, by simp [qh3_val, h1F], by simp [r1_val, h1F]⟩
  · -- Exit `j` loop (`jNat = 0`): handoff to `divmodNb2Tail_wp`!
    have hj0 : jNat = 0 := by omega
    subst hj0
    have hgtF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false := by decide
    refine wp_jnz_false hgtF ?_
    have ⟨hrLtD, hFinEq⟩ := hZeroInv rfl
    dsimp only [D] at hrLtD hFinEq
    rw [hD_eq] at hrLtD hFinEq
    exact divmodNb2Tail_wp (u_top := u1) (j := BitVec.ofNat 64 0)
      hnbGe2 hnbLeNa hsLt64 (by omega) hnr hbPos hrLtD hFinEq hmJ
      (fun q' r' m' h1 h2 => hQ q' r' m' (h1.trans hqL) h2)

public theorem divmodNb2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv : BitVec 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLeNa : nb.toNat ≤ na.toNat)
    (hsLt64 : s.toNat < 64)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hnbMax : nb.toNat ≤ 2 ^ 61) (hnaMax : na.toNat ≤ 2 ^ 61)
    (hbLastElem : bXs[nb.toNat - 1]'(by omega) ≠ 0#64)
    (hsClz : s = (bXs[nb.toNat - 1]'(by omega)).clz)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hd1Ge : 2 ^ 63 ≤ d1.toNat)
    (hd1Val : d1.toNat = (limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat) / 2 ^ (64 * (nb.toNat - 1)))
    (hinv : inv21Spec d1 inv)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodNb2Expr a na b nb q r s d1 inv) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  have hclz := clz64_bounds_of_ne_zero hbLastElem
  have hbNormLt : bVal * 2 ^ s.toNat < 2 ^ (64 * nb.toNat) := by
    have hsp := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ nb.toNat)] at hsp
    have hloLt := limbsVal_take_lt_pow bXs (nb.toNat - 1)
    have hpow : 2 ^ (64 * nb.toNat) = 2 ^ (64 * (nb.toNat - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have htopLt : (bXs[nb.toNat - 1]'(by omega)).toNat * 2 ^ s.toNat < 2 ^ 64 := by
      rw [hsClz]; exact hclz.2.2
    have hm1 : (bXs[nb.toNat - 1]'(by omega)).toNat * 2 ^ s.toNat + 1 ≤ 2 ^ 64 := htopLt
    have hm2 :
        2 ^ (64 * (nb.toNat - 1)) * ((bXs[nb.toNat - 1]'(by omega)).toNat * 2 ^ s.toNat + 1) ≤
        2 ^ (64 * nb.toNat) := by rw [hpow]; exact Nat.mul_le_mul_left _ hm1
    have hloShift : limbsVal (bXs.take (nb.toNat - 1)) * 2 ^ s.toNat <
        2 ^ (64 * (nb.toNat - 1)) * 2 ^ s.toNat :=
      Nat.mul_lt_mul_of_pos_right hloLt (Nat.two_pow_pos _)
    have hpowS : 2 ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    -- Wait: we only need bVal * 2^s < 2^(64*nb)!
    -- bVal < (topB + 1) * 2^(64*(nb-1)) ⇒ bVal * 2^s < (topB * 2^s + 2^s) * 2^(64*(nb-1))
    -- Actually, topB * 2^s + 2^s ≤ 2^64 since topB * 2^s is a multiple of 2^s and < 2^64!
    have htopNext : ((bXs[nb.toNat - 1]'(by omega)).toNat + 1) * 2 ^ s.toNat ≤ 2 ^ 64 := by
      have hdiv : (bXs[nb.toNat - 1]'(by omega)).toNat < 2 ^ (64 - s.toNat) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s.toNat)
        rw [← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by omega]; exact htopLt
      have hle : (bXs[nb.toNat - 1]'(by omega)).toNat + 1 ≤ 2 ^ (64 - s.toNat) := hdiv
      have hm := Nat.mul_le_mul_right (2 ^ s.toNat) hle
      rwa [← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by omega] at hm
    have hbLt : bVal < ((bXs[nb.toNat - 1]'(by omega)).toNat + 1) * 2 ^ (64 * (nb.toNat - 1)) := by
      dsimp only [bVal]
      rw [hsp, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]
      omega
    have hm3 : bVal * 2 ^ s.toNat < ((bXs[nb.toNat - 1]'(by omega)).toNat + 1) *
        2 ^ (64 * (nb.toNat - 1)) * 2 ^ s.toNat :=
      Nat.mul_lt_mul_of_pos_right hbLt (Nat.two_pow_pos _)
    have hm4 :
        ((bXs[nb.toNat - 1]'(by omega)).toNat + 1) * 2 ^ (64 * (nb.toNat - 1)) * 2 ^ s.toNat ≤
        2 ^ (64 * nb.toNat) := by
      rw [Nat.mul_right_comm, hpow, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]
      exact Nat.mul_le_mul_right _ htopNext
    exact Nat.lt_of_lt_of_le hm3 hm4
  unfold divmodNb2Expr
  refine LeanQbe.T.wp_join_group
    (fun (uv : Tup Val [i64]) mN =>
      ∃ (q1 r1 : List (BitVec 64)),
        q1.length = qXs.length ∧ r1.length = rXs.length ∧
        uv.1.toNat * 2 ^ (64 * na.toNat) + limbsVal (q1.take na.toNat) = aVal * 2 ^ s.toNat ∧
        limbsVal (r1.take nb.toNat) = bVal * 2 ^ s.toNat ∧
        uv.1.toNat < 2 ^ s.toNat ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q q1 ⋆ array64 r r1 ⋆ R) mN)
    ?_ ?_
  · intro _ ⟨u_top0, ⟨⟩⟩ mN ⟨q1, r1, hq1L, hr1L, hNormA, hNormB, huTopLtS, hmN⟩
    step_pure
    have hnb2Eq : nb - 2#64 = BitVec.ofNat 64 (nb.toNat - 2) :=
      bv64_sub_ofNat hnbGe2
    refine wp_load_r (i := nb.toNat - 2)
      (by dsimp only [Arg.val]; rw [hnb2Eq, bv64_mul8_ofNat]) (by omega) hmN ?_
    step_pure
    have hd1Top : r1[nb.toNat - 1]'(by omega) = d1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hd1Val, ← hNormB]
      have hsp := limbsVal_take_succ (xs := r1) (i := nb.toNat - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ nb.toNat)] at hsp
      have hloLt := limbsVal_take_lt_pow r1 (nb.toNat - 1)
      rw [hsp, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1))),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hloLt, Nat.zero_add]
    have huTopLt : u_top0.toNat * 2 ^ (64 * nb.toNat) +
        limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) <
      2 ^ 64 * limbsVal (r1.take nb.toNat) := by
      -- Since u_top0 < 2^s ≤ 2^63 ≤ d1 ≤ D / 2^(64*(nb-1)), u_top0 < d1 ⇒ u_top0 + 1 ≤ d1!
      have hpowS : 2 ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only at huTopLtS
      have huLtD1 : u_top0.toNat + 1 ≤ d1.toNat := by omega
      have hDge : d1.toNat * 2 ^ (64 * (nb.toNat - 1)) ≤ limbsVal (r1.take nb.toNat) := by
        have hsp := limbsVal_take_succ (xs := r1) (i := nb.toNat - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ nb.toNat), hd1Top] at hsp
        rw [hsp, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]; exact Nat.le_add_left _ _
      have hremLt :
          limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) < 2 ^ (64 * nb.toNat) := by
        simpa [List.length_take_of_le
          (by simp [hq1L]; omega : nb.toNat ≤ (q1.drop (na.toNat - nb.toNat)).length)] using
          limbsVal_lt_pow ((q1.drop (na.toNat - nb.toNat)).take nb.toNat)
      have hpow : 2 ^ (64 * nb.toNat) = 2 ^ 64 * 2 ^ (64 * (nb.toNat - 1)) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have h1 :
          (u_top0.toNat + 1) * 2 ^ (64 * nb.toNat) ≤ 2 ^ 64 * limbsVal (r1.take nb.toNat) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (u_top0.toNat + 1), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ huLtD1) hDge)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hj0Eq : na - nb + 1#64 = BitVec.ofNat 64 (na.toNat - nb.toNat + 1) := by
      have hsub : na - nb = BitVec.ofNat 64 (na.toNat - nb.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnbLeNa), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := na.isLt; omega)]
      rw [hsub, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
    exact divmodNb2JLoop_wp hnbGe2 hnbLeNa hsLt64 (by omega) (by omega) hbPos hd1Ge hinv
      hNormB hd1Top rfl huTopLt hNormA hj0Eq hnbMax hnaMax hmN
      (fun q' r' m' h1 h2 => hQ q' r' m' (h1.trans hq1L) (h2.trans hr1L))
  · -- Normalization entry: `if (s == 0)` copy `a->q`, `b->r`, else `shl` `a->q`, `b->r`
    intro Jn hJn
    step_pure
    by_cases hs0 : s = 0#64
    · have hbeqT : (s == 0#64) = true := by rw [hs0]; rfl
      refine wp_jnz_true hbeqT ?_
      -- Copy `a[0..na)` to `q[0..na)`
      refine wp_loop_inv
        (fun (iv : Tup Val [i64]) mI =>
          ∃ (iNat : Nat) (qCur : List (BitVec 64)),
            iNat ≤ na.toNat ∧ iv.1 = BitVec.ofNat 64 iNat ∧ qCur.length = qXs.length ∧
            limbsVal (qCur.take iNat) = limbsVal (aXs.take iNat) ∧
            (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mI)
        (fun (iv : Tup Val [i64]) _ => na.toNat - iv.1.toNat)
        (fun Ji hJi => by
          step_jump; apply hJi; exact ⟨0, qXs, Nat.zero_le _, rfl, rfl, by simp, hm⟩)
        ?_
      intro Ji ⟨iBv, ⟨⟩⟩ mI ⟨iNat, qCur, hiLe, hiEq, hqL, hqVal, hmI⟩ hRecI
      dsimp only at hiEq; subst iBv
      have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe na.isLt
      have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
      step_pure
      by_cases hiLt : iNat < na.toNat
      · have hultT : (BitVec.ofNat 64 iNat).ult na = true := by
          rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hiLt
        refine wp_jnz_true hultT ?_
        step_pure
        refine wp_load_a (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        refine wp_store_q (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        intro mI' hmI'
        step_pure; step_jump
        have hi1Eq : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
        apply hRecI
        · dsimp only
          rw [hi1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hiToNat]; omega
        · refine ⟨iNat + 1, qCur.set iNat (aXs[iNat]'(by omega)), by omega,
            hi1Eq, by simp [hqL], ?_, hmI'⟩
          rw [limbsVal_take_set_succ qCur _ (by omega), limbsVal_take_succ (by omega), hqVal]
      · have hiEqNa : iNat = na.toNat := by omega
        subst hiEqNa
        have hultF : (BitVec.ofNat 64 na.toNat).ult na = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
        refine wp_jnz_false hultF ?_
        -- Copy `b[0..nb)` to `r[0..nb)`
        refine wp_loop_inv
          (fun (jv : Tup Val [i64]) mK =>
            ∃ (kNat : Nat) (rCur : List (BitVec 64)),
              kNat ≤ nb.toNat ∧ jv.1 = BitVec.ofNat 64 kNat ∧ rCur.length = rXs.length ∧
              limbsVal (rCur.take kNat) = limbsVal (bXs.take kNat) ∧
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur ⋆ R) mK)
          (fun (jv : Tup Val [i64]) _ => nb.toNat - jv.1.toNat)
          (fun Jk hJk => by
            step_jump; apply hJk; exact ⟨0, rXs, Nat.zero_le _, rfl, rfl, by simp, hmI⟩)
          ?_
        intro Jk ⟨kBv, ⟨⟩⟩ mK ⟨kNat, rCur, hkLe, hkEq, hrL, hrVal, hmK⟩ hRecK
        dsimp only at hkEq; subst kBv
        have hkLt64 : kNat < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe nb.isLt
        have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat := ArrayCursorInv.toNat_ofNat_lt hkLt64
        step_pure
        by_cases hkLt : kNat < nb.toNat
        · have hultT : (BitVec.ofNat 64 kNat).ult nb = true := by
            rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact hkLt
          refine wp_jnz_true hultT ?_
          step_pure
          refine wp_load_b (i := kNat)
            (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmK ?_
          refine wp_store_r (i := kNat)
            (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmK ?_
          intro mK' hmK'
          step_pure; step_jump
          have hk1Eq : BitVec.ofNat 64 kNat + 1#64 = BitVec.ofNat 64 (kNat + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          apply hRecK
          · dsimp only
            rw [hk1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hkToNat]; omega
          · refine ⟨kNat + 1, rCur.set kNat (bXs[kNat]'(by omega)), by omega,
              hk1Eq, by simp [hrL], ?_, hmK'⟩
            rw [limbsVal_take_set_succ rCur _ (by omega), limbsVal_take_succ (by omega), hrVal]
        · have hkEqNb : kNat = nb.toNat := by omega
          subst hkEqNb
          have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
            rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; omega
          refine wp_jnz_false hultF ?_
          step_jump
          exact hJn (0#64, ()) mK ⟨qCur, rCur, hqL, hrL,
            by simp [hs0, aVal, hqVal], by simp [hs0, bVal, hrVal],
            by simp [hs0], hmK⟩
    · -- `s > 0`: shift `a` left by `s` into `q` (`u_top = carry`), shift `b` left by `s` into `r`
      have hbeqF : (s == 0#64) = false := beq_false_of_ne hs0
      have hsPos : 0 < s.toNat := bv64_toNat_pos_of_ne hs0
      have h64s : (64#64 - s).toNat = 64 - s.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change s.toNat ≤ 64; omega))
      have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
      have h64sMod : (64#64 - s).toNat % 64 = 64 - s.toNat := by
        rw [h64s, Nat.mod_eq_of_lt (by omega)]
      refine wp_jnz_false hbeqF ?_
      step_pure
      -- Shift `a[0..na)` into `q[0..na)`: state = (carry, i)
      refine wp_loop_inv
        (fun (ci : Tup Val [i64, i64]) mI =>
          ∃ (iNat : Nat) (qCur : List (BitVec 64)),
            iNat ≤ na.toNat ∧ ci.2.1 = BitVec.ofNat 64 iNat ∧ qCur.length = qXs.length ∧
            ci.1.toNat < 2 ^ s.toNat ∧
            limbsVal (qCur.take iNat) + 2 ^ (64 * iNat) * ci.1.toNat =
              limbsVal (aXs.take iNat) * 2 ^ s.toNat ∧
            (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mI)
        (fun (ci : Tup Val [i64, i64]) _ => na.toNat - ci.2.1.toNat)
        (fun Ji hJi => by
          step_jump; apply hJi
          exact ⟨0, qXs, Nat.zero_le _, rfl, rfl, Nat.two_pow_pos _, by simp, hm⟩)
        ?_
      intro Ji ⟨cyA, iBv, ⟨⟩⟩ mI ⟨iNat, qCur, hiLe, hiEq, hqL, hcyLt, hqVal, hmI⟩ hRecI
      dsimp only at hiEq; subst iBv
      have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe na.isLt
      have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
      step_pure
      by_cases hiLt : iNat < na.toNat
      · have hultT : (BitVec.ofNat 64 iNat).ult na = true := by
          rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hiLt
        refine wp_jnz_true hultT ?_
        step_pure
        refine wp_load_a (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        step_pure
        refine wp_store_q (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmI ?_
        intro mI' hmI'
        step_pure; step_jump
        have hi1Eq : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
        have ⟨hCyNextLt, hStepEq⟩ :=
          limbsVal_shl_step hsLt64 hcyLt hqVal (v := aXs[iNat]'(by omega))
        dsimp only at hCyNextLt hStepEq
        apply hRecI
        · dsimp only
          rw [hi1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hiToNat]; omega
        · refine ⟨iNat + 1, qCur.set iNat _, by omega,
            hi1Eq, by simp [hqL], ?_, ?_, hmI'⟩
          · dsimp only; rw [h64sMod]
            have hsBvEq : BitVec.ofNat 64 s.toNat = s := bv64_ofNat_toNat s
            rw [hsBvEq, h64s] at hCyNextLt; exact hCyNextLt
          · dsimp only
            rw [limbsVal_take_set_succ qCur _ (by omega), limbsVal_take_succ (by omega),
              hsMod, h64sMod]
            have hsBvEq : BitVec.ofNat 64 s.toNat = s := bv64_ofNat_toNat s
            rw [hsBvEq, h64s] at hStepEq; exact hStepEq
      · have hiEqNa : iNat = na.toNat := by omega
        subst hiEqNa
        have hultF : (BitVec.ofNat 64 na.toNat).ult na = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
        refine wp_jnz_false hultF ?_
        -- Shift `b[0..nb)` into `r[0..nb)`: state = (carry, i)
        refine wp_loop_inv
          (fun (ci : Tup Val [i64, i64]) mK =>
            ∃ (kNat : Nat) (rCur : List (BitVec 64)),
              kNat ≤ nb.toNat ∧ ci.2.1 = BitVec.ofNat 64 kNat ∧ rCur.length = rXs.length ∧
              ci.1.toNat < 2 ^ s.toNat ∧
              limbsVal (rCur.take kNat) + 2 ^ (64 * kNat) * ci.1.toNat =
                limbsVal (bXs.take kNat) * 2 ^ s.toNat ∧
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur ⋆ R) mK)
          (fun (ci : Tup Val [i64, i64]) _ => nb.toNat - ci.2.1.toNat)
          (fun Jk hJk => by
            step_jump; apply hJk
            exact ⟨0, rXs, Nat.zero_le _, rfl, rfl, Nat.two_pow_pos _, by simp, hmI⟩)
          ?_
        intro Jk ⟨cyB, kBv, ⟨⟩⟩ mK ⟨kNat, rCur, hkLe, hkEq, hrL, hcyBLt, hrVal, hmK⟩ hRecK
        dsimp only at hkEq; subst kBv
        have hkLt64 : kNat < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe nb.isLt
        have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat := ArrayCursorInv.toNat_ofNat_lt hkLt64
        step_pure
        by_cases hkLt : kNat < nb.toNat
        · have hultT : (BitVec.ofNat 64 kNat).ult nb = true := by
            rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact hkLt
          refine wp_jnz_true hultT ?_
          step_pure
          refine wp_load_b (i := kNat)
            (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmK ?_
          step_pure
          refine wp_store_r (i := kNat)
            (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat]) (by omega) hmK ?_
          intro mK' hmK'
          step_pure; step_jump
          have hk1Eq : BitVec.ofNat 64 kNat + 1#64 = BitVec.ofNat 64 (kNat + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          have ⟨hCyNextLt, hStepEq⟩ :=
            limbsVal_shl_step hsLt64 hcyBLt hrVal (v := bXs[kNat]'(by omega))
          dsimp only at hCyNextLt hStepEq
          apply hRecK
          · dsimp only
            rw [hk1Eq, ArrayCursorInv.toNat_ofNat_lt (by omega), hkToNat]; omega
          · refine ⟨kNat + 1, rCur.set kNat _, by omega,
              hk1Eq, by simp [hrL], ?_, ?_, hmK'⟩
            · dsimp only; rw [h64sMod]
              have hsBvEq : BitVec.ofNat 64 s.toNat = s := bv64_ofNat_toNat s
              rw [hsBvEq, h64s] at hCyNextLt; exact hCyNextLt
            · dsimp only
              rw [limbsVal_take_set_succ rCur _ (by omega), limbsVal_take_succ (by omega),
                hsMod, h64sMod]
              have hsBvEq : BitVec.ofNat 64 s.toNat = s := bv64_ofNat_toNat s
              rw [hsBvEq, h64s] at hStepEq; exact hStepEq
        · have hkEqNb : kNat = nb.toNat := by omega
          subst hkEqNb
          have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
            rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; omega
          refine wp_jnz_false hultF ?_
          step_jump; apply hJn
          dsimp only at hcyBLt hrVal hcyLt hqVal
          have hcyB0 : cyB.toNat = 0 := by
            rcases Nat.eq_zero_or_pos cyB.toNat with h0 | hp
            · exact h0
            · have hm : 2 ^ (64 * nb.toNat) * 1 ≤ 2 ^ (64 * nb.toNat) * cyB.toNat :=
                Nat.mul_le_mul_left _ hp
              rw [Nat.mul_one] at hm
              dsimp only [bVal] at hbNormLt
              omega
          have hrExact : limbsVal (rCur.take nb.toNat) = bVal * 2 ^ s.toNat := by
            rw [hcyB0, Nat.mul_zero, Nat.add_zero] at hrVal; exact hrVal
          refine ⟨qCur, rCur, hqL, hrL, ?_, hrExact, hcyLt, hmK⟩
          rw [Nat.mul_comm cyA.toNat, Nat.add_comm]; exact hqVal

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
