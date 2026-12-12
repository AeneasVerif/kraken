/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Modular Sub-Expression WP Proofs for `bn_divmod` (`DivModLoops`)

Sub-AST extractions (`c0_subexpr!`) from `bn_divmod_body` plus WP proofs for:
- `divmodLt_wp` (`na < nb`)
- `divmodEqS0_wp` (`na == nb && s == 0`)
- `divmodNb1S0_wp` (`nb == 1, s == 0`)
- `divmodNb1SPos_wp` (`nb == 1, s > 0`)
- `divmodAfterEqS0_wp` (`d1`, `inv21` warmup + exactness guard loop)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.LimbGrind

/-! ## 1. Sub-AST Extractions from `bn_divmod_body` -/

c0_subexpr! divmodLtExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzT ]

c0_subexpr! divmodEqS0Expr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT ]

c0_subexpr! divmodAfterEqS0Expr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0 ]

private c0_subexpr! divmodInv21GuardExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0 ]

c0_subexpr! divmodPostInvExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0 ]

c0_subexpr! divmodNb1S0Expr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzT, group, entry, letSkip 1, jnzT ]

c0_subexpr! divmodNb1SPosExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzT, group, entry, letSkip 1, jnzF ]

c0_subexpr! divmodNb2Expr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzF ]

c0_subexpr! divmodNb2JLoopExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 2 ]

c0_subexpr! divmodNb2SubmulExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 2
  , group, body 0, letSkip 1, jnzT
  , letSkip 5, loadSkip 1
  , group, body 0 ]

c0_subexpr! divmodNb2TailExpr from bn_divmod_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzF
  , group, body 0
  , letSkip 3, loadSkip 1, letSkip 2
  , group, body 0, letSkip 1, jnzF ]

/-! ## 2. Pure Helpers -/

private theorem bv64_subb_step_eq (x y : BitVec 64) (bin bout : Bool)
    (hb : bout = true ↔ x.toNat < y.toNat + bin.toNat) :
    (x - y - BitVec.ofNat 64 bin.toNat).toNat + y.toNat + bin.toNat =
      x.toNat + bout.toNat * 2 ^ 64 := by
  rw [show bout = decide (x.toNat < y.toNat + bin.toNat) from
    Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)]
  exact bv64_subb_eq x y bin

private theorem limbsVal_drop_set_step (xs : List (BitVec 64)) {i' iNat na : Nat} (v : BitVec 64)
    (hi' : i' + 1 = iNat) (hiLe : iNat ≤ na) (hna : na ≤ xs.length) :
    limbsVal (((xs.set i' v).drop i').take (na - i')) =
      v.toNat + 2 ^ 64 * limbsVal ((xs.drop iNat).take (na - iNat)) := by
  have h := limbsVal_slice_split (xs.set i' v) i' 1 (na - i') (by omega)
    (by rw [List.length_set]; omega)
  rw [hi', show na - i' - 1 = na - iNat by omega,
    LimbGrind.list_drop_set_of_lt xs i' iNat v (by omega),
    list_take_succ_append (by rw [List.length_drop, List.length_set]; omega)] at h
  simpa [limbsVal_cons, limbsVal_nil] using h

private theorem div21_pair_spec {rem u0 d1 inv : BitVec 64}
    (hd1Ge : 2 ^ 63 ≤ d1.toNat) (hremLt : rem.toNat < d1.toNat) (hinv : inv21Spec d1 inv) :
    let ql0 := inv * rem
    let qh0 := BitVec.ofNat 64 (inv.toNat * rem.toNat / 2 ^ 64)
    let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
    let qh2 := (qh0 + rem + BitVec.ofNat 64 c0.toNat) + 1#64
    let r0 := u0 - qh2 * d1
    let qh3 := if ql.ult r0 then qh2 - 1#64 else qh2
    let r1 := if ql.ult r0 then r0 + d1 else r0
    let qh4 := if d1.ule r1 then qh3 + 1#64 else qh3
    let r2 := if d1.ule r1 then r1 - d1 else r1
    qh4.toNat * d1.toNat + r2.toNat = rem.toNat * 2 ^ 64 + u0.toNat ∧ r2.toNat < d1.toNat := by
  dsimp only
  have h := div21_spec hd1Ge hremLt hinv (u0 := u0); dsimp only at h
  cases h1 : (inv * rem + u0 + BitVec.ofNat 64 false.toNat).ult _ <;>
    simp only [h1, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
    (cases h2 : d1.ule _ <;> simp only [h2, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> exact h)

private theorem dm_sep_pull1 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (A ⋆ (B ⋆ C ⋆ D ⋆ R)) := by ac_rfl
private theorem dm_sep_pull2 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (B ⋆ (A ⋆ C ⋆ D ⋆ R)) := by ac_rfl
private theorem dm_sep_pull3 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (C ⋆ (A ⋆ B ⋆ D ⋆ R)) := by ac_rfl
private theorem dm_sep_pull3_from4 (A B C D R : Mem 64 → Prop) :
    (D ⋆ (A ⋆ B ⋆ C ⋆ R)) = (C ⋆ (A ⋆ B ⋆ D ⋆ R)) := by ac_rfl
private theorem dm_sep_pull4 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (D ⋆ (A ⋆ B ⋆ C ⋆ R)) := by ac_rfl

private theorem wp_let_copy_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.copy i64) a) k) m = wp Γ Q X (k (a.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_copy_eq]
private theorem wp_let_add_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.add i64) a) k) m =
      wp Γ Q X (k (a.1.val + a.2.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_add_eq, LeanQbe.T.lift2]
private theorem wp_let_sub_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) a) k) m =
      wp Γ Q X (k (a.1.val - a.2.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_sub_eq, LeanQbe.T.lift2]
private theorem wp_let_mul_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) a) k) m =
      wp Γ Q X (k (a.1.val * a.2.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_mul_eq, LeanQbe.T.lift2]
private theorem wp_let_lshr_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) a) k) m =
      wp Γ Q X (k (a.1.val >>> (a.2.1.val.toNat % 64), ())) m := by
  simp only [LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.lift2]
private theorem wp_let_shl_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) a) k) m =
      wp Γ Q X (k (a.1.val <<< (a.2.1.val.toNat % 64), ())) m := by
  simp only [LeanQbe.T.wp_let_shl_eq, LeanQbe.T.lift2]
private theorem wp_let_or_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.or i64) a) k) m =
      wp Γ Q X (k (a.1.val ||| a.2.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_or_eq, LeanQbe.T.lift2]
private theorem wp_let_cmp_dm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (c : CmpOp) (a : Tup (Arg Val) [i64, i64]) (k : Tup Val [.bool] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) a) k) m =
      wp Γ Q X (k (c.evalBits a.1.val a.2.1.val, ())) m := by
  simp only [LeanQbe.T.wp_let_cmp_eq, cast_eq, LeanQbe.T.liftCmp]

local macro "dm_let" : tactic =>
  `(tactic| (
    try dsimp (config := { zeta := false, zetaDelta := false }) only [
      LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there]
    repeat (first
      | rw [wp_let_copy_dm]
      | rw [wp_let_add_dm]
      | rw [wp_let_sub_dm]
      | rw [wp_let_mul_dm]
      | rw [wp_let_lshr_dm]
      | rw [wp_let_shl_dm]
      | rw [wp_let_or_dm]
      | rw [wp_let_cmp_dm]
      | rw [wp_let_addc_p2]
      | rw [wp_let_subb_p2]
      | rw [LeanQbe.T.wp_let_umulw_eq])
    try dsimp (config := { zeta := false, zetaDelta := false }) only [
      Prod.fst, Prod.snd, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.lift2, LeanQbe.T.CmpOp.evalBits, LeanQbe.T.vals_nil, LeanQbe.T.vals_cons]))

local macro "dm_jump" : tactic =>
  `(tactic| (
    rw [LeanQbe.T.wp_jump]
    try dsimp (config := { zeta := false, zetaDelta := false }) only [
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val]))

private theorem wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val Ty.bool} {t f : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t f) m := by
  rw [wp_jnz]; exact ⟨fun _ => ht, fun h => absurd (h.symm.trans hc) Bool.false_ne_true⟩

private theorem wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val Ty.bool} {t f : Expr Val Cont rs} (hc : c.val = false)
    (hf : wp Γ Q X f m) : wp Γ Q X (.jnz c t f) m := by
  rw [wp_jnz]; exact ⟨fun h => absurd (hc.symm.trans h) Bool.false_ne_true, fun _ => hf⟩

private theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 heq hi hm hk

private theorem wp_st64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {v a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi hm hk

private theorem dm_ult_true_bv {x : Nat} {n : BitVec 64} (h : x < n.toNat) :
    ((BitVec.ofNat 64 x).ult n) = true := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h n.isLt)]
  exact h

private theorem dm_ult_false_bv {x : Nat} {n : BitVec 64} (h : ¬x < n.toNat) (hx : x < 2 ^ 64) :
    ((BitVec.ofNat 64 x).ult n) = false := by
  rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  exact h

private theorem dm_gt0_true_bv {x : Nat} (hpos : 0 < x) (hx : x < 2 ^ 64) :
    ((0#64 : BitVec 64).ult (BitVec.ofNat 64 x)) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.zero_mod,
    decide_eq_true_eq]
  exact hpos

private theorem dm_gt0_false_bv {x : Nat} (h0 : ¬0 < x) (hx : x < 2 ^ 64) :
    ((0#64 : BitVec 64).ult (BitVec.ofNat 64 x)) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.zero_mod,
    decide_eq_false_iff_not]
  exact h0

private theorem dm_lt_of_lt_eq {i n l : Nat} (hi : i < n) (hl : l = n) : i < l :=
  hl.symm ▸ hi
private theorem dm_lt_of_lt_le_eq {i n l k : Nat} (hi : i < n) (hn : n ≤ k) (hl : l = k) :
    i < l :=
  hl.symm ▸ Nat.lt_of_lt_of_le hi hn
private theorem dm_sub1_toNat {n : Nat} (hp : 0 < n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1).toNat = n - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hp)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
private theorem dm_sub1_bv {n : Nat} (hp : 0 < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [dm_sub1_toNat hp hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn)]
private theorem bv64_mul8_ofNat_eq (k : Nat) :
    BitVec.ofNat 64 k * 8 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
private theorem dm_mul8_sub1 {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1) * 8 = BitVec.ofNat 64 (8 * (n - 1)) := by
  rw [dm_sub1_bv hn hlt, bv64_mul8_ofNat_eq]
private theorem dm_mul8_sub2 {n : Nat} (hn : 2 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1 - 1) * 8 = BitVec.ofNat 64 (8 * (n - 1 - 1)) := by
  rw [dm_sub1_bv (by omega) hlt,
    dm_sub1_bv (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt), bv64_mul8_ofNat_eq]

private theorem div21_spos_step_arith (qTail q4 rem u0 d1 r2 : Nat)
    (hd : q4 * d1 + r2 = rem * 2 ^ 64 + u0) :
    (qTail * d1 + rem) * 2 ^ 64 + u0 = (q4 + 2 ^ 64 * qTail) * d1 + r2 := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 ^ 64) qTail, Nat.mul_assoc qTail (2 ^ 64) d1,
    Nat.mul_comm (2 ^ 64) d1, ← Nat.mul_assoc]
  omega

/-! ## 3. Branch `na < nb` (`divmodLt_wp`) -/

set_option linter.unusedVariables false in
public theorem divmodLt_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : na.toNat < nb.toNat)
    (hna : na.toNat ≤ aXs.length)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (haLenMax : aXs.length ≤ 2 ^ 61)
    (hrLenMax : rXs.length ≤ 2 ^ 61)
    (hbGePow : 2 ^ (64 * (nb.toNat - 1)) ≤ limbsVal (bXs.take nb.toNat))
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodLtExpr a na nb q r) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  have haLtPow : aVal < 2 ^ (64 * na.toNat) := by
    simpa [aVal, List.length_take_of_le hna] using limbsVal_lt_pow (aXs.take na.toNat)
  have haLtB : aVal < bVal := Nat.lt_of_lt_of_le haLtPow
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hbGePow)
  unfold divmodLtExpr
  refine wp_cursor_up_loop 0 na.toNat na.isLt
    (α := List (BitVec 64) × List (BitVec 64))
    (fun iNat ⟨qCur, rCur⟩ mL =>
      qCur.length = qXs.length ∧ rCur.length = rXs.length ∧
      limbsVal (qCur.take iNat) = 0 ∧
      limbsVal (rCur.take iNat) = limbsVal (aXs.take iNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur ⋆ R) mL)
    (fun J hJ => by dm_jump; exact hJ (qXs, rXs) m (Nat.zero_le _) ⟨rfl, rfl, by simp, by simp, hm⟩)
    ?_
  intro J iNat ⟨qCur, rCur⟩ mL hiLe hiLt64 hiToNat ⟨hqL, hrL, hqZ, hrEq, hmL⟩ hRec
  rw [Blocks.get_here]; dm_let
  by_cases hiLtNa : iNat < na.toNat
  · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_ult_true_bv hiLtNa) ?_
    dm_let
    refine wp_ld64 (i := iNat) (sep_cast hmL (dm_sep_pull1 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (Nat.lt_of_lt_of_le hiLtNa hna) ?_
    dm_let
    refine wp_st64 (i := iNat) (sep_cast hmL (dm_sep_pull4 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (dm_lt_of_lt_le_eq hiLtNa (Nat.le_trans (Nat.le_of_lt hlt) hnr) hrL)
      fun mPost0 hmPost0 => ?_
    dm_let
    refine wp_st64 (i := iNat) (sep_cast hmPost0 (dm_sep_pull3_from4 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (dm_lt_of_lt_le_eq hiLtNa hnq hqL) fun mPost hmPost => ?_
    dm_let; dm_jump
    refine hRec (qCur.set iNat 0#64, rCur.set iNat (aXs[iNat]'(Nat.lt_of_lt_of_le hiLtNa hna)))
      mPost hiLtNa ⟨by simp [hqL], by simp [hrL], ?_, ?_,
        sep_cast hmPost (dm_sep_pull3 _ _ _ _ _).symm⟩
    · rw [limbsVal_take_set_succ qCur 0#64 (by omega), hqZ]; simp
    · rw [limbsVal_take_set_succ rCur _ (by omega), limbsVal_take_succ (by omega), hrEq]
  · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_ult_false_bv hiLtNa hiLt64) ?_
    have hiEqNa : iNat = na.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hiLtNa)
    subst hiEqNa
    refine wp_cursor_up_loop na.toNat nb.toNat nb.isLt (α := List (BitVec 64))
      (fun kNat rCur' mK =>
        rCur'.length = rXs.length ∧
        limbsVal (rCur'.take kNat) = aVal ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur' ⋆ R) mK)
      (fun J2 hJ2 => by dm_jump; exact hJ2 rCur mL (Nat.le_of_lt hlt) ⟨hrL, hrEq, hmL⟩)
      ?_
    intro J2 kNat rCur' mK hkLe hkLt64 hkToNat ⟨hrL', hrVal', hmK⟩ hRec2
    rw [Blocks.get_here]; dm_let
    by_cases hkLtNb : kNat < nb.toNat
    · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_ult_true_bv hkLtNb) ?_
      dm_let
      refine wp_st64 (i := kNat) (sep_cast hmK (dm_sep_pull4 _ _ _ _ _))
        (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
        (dm_lt_of_lt_le_eq hkLtNb hnr hrL') fun mPost hmPost => ?_
      dm_let; dm_jump
      refine hRec2 (rCur'.set kNat 0#64) mPost hkLtNb
        ⟨by simp [hrL'], ?_, sep_cast hmPost (dm_sep_pull4 _ _ _ _ _).symm⟩
      rw [limbsVal_take_set_succ rCur' 0#64 (by omega), hrVal']; simp
    · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_ult_false_bv hkLtNb hkLt64) ?_
      have hkEqNb : kNat = nb.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hkLtNb)
      subst hkEqNb; rw [wp_ret]
      exact hQ qCur rCur' mK hqL hrL'
        (by rw [hqZ]; exact (Nat.div_eq_of_lt haLtB).symm)
        (by rw [hrVal']; exact (Nat.mod_eq_of_lt haLtB).symm) hmK

/-! ## 4. Branch `na == nb && s == 0` (`divmodEqS0_wp`) -/

set_option linter.unusedVariables false in
public theorem divmodEqS0_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnbPos : 0 < nb.toNat) (hnaEqNb : na = nb)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hs0 : (bXs[nb.toNat - 1]'(by omega)).clz = 0#64)
    (hbLastElem : bXs[nb.toNat - 1]'(by omega) ≠ 0#64)
    (haLenMax : aXs.length ≤ 2 ^ 61) (hbLenMax : bXs.length ≤ 2 ^ 61)
    (hqLenMax : qXs.length ≤ 2 ^ 61)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodEqS0Expr a b nb q r) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  have hnaNbNat : na.toNat = nb.toNat := congrArg BitVec.toNat hnaEqNb
  have haLtPow : aVal < 2 ^ (64 * nb.toNat) := by
    dsimp only [aVal]; rw [hnaNbNat]
    simpa [List.length_take_of_le (by omega : nb.toNat ≤ aXs.length)] using
      limbsVal_lt_pow (aXs.take nb.toNat)
  have htopGe : 2 ^ 63 ≤ (bXs[nb.toNat - 1]'(by omega)).toNat :=
    (clz64_eq_zero_iff_ge_pow63 hbLastElem).mp hs0
  have hbGeHigh : 2 ^ (64 * nb.toNat - 1) ≤ bVal := by
    have hsplit := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel hnbPos] at hsplit
    have hpow : 2 ^ (64 * nb.toNat - 1) = 2 ^ (64 * (nb.toNat - 1)) * 2 ^ 63 := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hm1 : 2 ^ (64 * (nb.toNat - 1)) * 2 ^ 63 ≤
        2 ^ (64 * (nb.toNat - 1)) * (bXs[nb.toNat - 1]'(by omega)).toNat :=
      Nat.mul_le_mul_left _ htopGe
    dsimp only [bVal] at hsplit hm1 ⊢; omega
  unfold divmodEqS0Expr
  refine wp_pair_up_loop 0 nb.toNat nb.isLt (t0 := Ty.bool)
    (α := List (BitVec 64))
    (fun jjNat br rSub mSub =>
      rSub.length = rXs.length ∧
      limbsVal (rSub.take jjNat) + limbsVal (bXs.take jjNat) =
        limbsVal (aXs.take jjNat) + (if br then 1 else 0) * 2 ^ (64 * jjNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rSub ⋆ R) mSub)
    (fun Jsub hJsub => by dm_jump; exact hJsub false rXs m (Nat.zero_le _) ⟨rfl, by simp, hm⟩)
    ?_
  intro Jsub jjNat br rSub mSub hjjLe hjjLt64 hjjToNat ⟨hrL, hSubInv, hmSub⟩ hRecSub
  rw [Blocks.get_here]; dm_let
  by_cases hjjLtNb : jjNat < nb.toNat
  · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_ult_true_bv hjjLtNb) ?_
    dm_let
    refine wp_ld64 (i := jjNat) (sep_cast hmSub (dm_sep_pull1 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (dm_lt_of_lt_le_eq hjjLtNb (hnaNbNat ▸ hna) rfl) ?_
    dm_let
    refine wp_ld64 (i := jjNat) (sep_cast hmSub (dm_sep_pull2 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (Nat.lt_of_lt_of_le hjjLtNb hnb) ?_
    dm_let
    refine wp_st64 (i := jjNat) (sep_cast hmSub (dm_sep_pull4 _ _ _ _ _))
      (by dsimp only [Arg.val, lift2]; rw [bv64_mul8_ofNat_eq])
      (dm_lt_of_lt_le_eq hjjLtNb hnr hrL) fun mPost hmPost => ?_
    dm_let; dm_jump
    let aj := aXs[jjNat]'(dm_lt_of_lt_le_eq hjjLtNb (hnaNbNat ▸ hna) rfl)
    let bj := bXs[jjNat]'(Nat.lt_of_lt_of_le hjjLtNb hnb)
    refine hRecSub _ (rSub.set jjNat (aj - bj - BitVec.ofNat 64 br.toNat))
      mPost hjjLtNb ⟨by simp [hrL], ?_, sep_cast hmPost (dm_sep_pull4 _ _ _ _ _).symm⟩
    rw [limbsVal_take_set_succ rSub _ (by omega),
      limbsVal_take_succ (by omega), limbsVal_take_succ (by omega)]
    exact subb_limbs_step hSubInv (bv64_subb_step_eq aj bj br _ decide_eq_true_iff)
  · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_ult_false_bv hjjLtNb hjjLt64) ?_
    have hjjEqNb : jjNat = nb.toNat := Nat.le_antisymm hjjLe (Nat.le_of_not_lt hjjLtNb)
    subst hjjEqNb
    have hres := divmod_na_eq_nb_s0
      (aVal := aVal) (bVal := bVal) (rVal := limbsVal (rSub.take nb.toNat))
      (nb := nb.toNat) (br := br)
      haLtPow hbGeHigh (limbsVal_take_lt_pow rSub nb.toNat)
      (by dsimp only [aVal, bVal]; rw [hnaNbNat]; exact hSubInv)
    refine LeanQbe.T.wp_join_group
      (fun (qv : Tup Val [i64]) m1 => m1 = mSub ∧ qv.1 = if br then 0#64 else 1#64) ?_ ?_
    · intro _ ⟨qv, ⟨⟩⟩ m1 ⟨hm1, hqv⟩
      subst m1; rw [Blocks.get_here]; dsimp only at hqv; subst hqv; dm_let
      refine wp_st64 (i := 0) (sep_cast hmSub (dm_sep_pull3 _ _ _ _ _))
        (by dsimp only [Arg.val]; rfl) (Nat.lt_of_lt_of_le hnbPos (hnaNbNat ▸ hnq))
        fun mPost0 hmPost0 => ?_
      dm_let
      let q0 := qXs.set 0 (if br then 0#64 else 1#64)
      have hq0L : q0.length = qXs.length := by simp [q0]
      have hq0Val : limbsVal (q0.take 1) = (if br then 0 else 1) := by
        rw [list_take_succ_append (by omega)]; simp [q0]; cases br <;> rfl
      refine wp_cursor_up_loop 1 nb.toNat nb.isLt (α := List (BitVec 64))
        (fun iNat qCur mI =>
          qCur.length = qXs.length ∧
          limbsVal (qCur.take iNat) = (if br then 0 else 1) ∧
          (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rSub ⋆ R) mI)
        (fun Ji hJi => by
          dm_jump
          exact hJi q0 mPost0 hnbPos
            ⟨hq0L, hq0Val, sep_cast hmPost0 (dm_sep_pull3 _ _ _ _ _).symm⟩)
        ?_
      intro Ji iNat qCur mI hiLe hiLt64 hiToNat ⟨hqL, hqVal, hmI⟩ hRecI
      rw [Blocks.get_here]; dm_let
      by_cases hiLtNb : iNat < nb.toNat
      · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_ult_true_bv hiLtNb) ?_
        dm_let
        refine wp_st64 (i := iNat) (sep_cast hmI (dm_sep_pull3 _ _ _ _ _))
          (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
          (dm_lt_of_lt_le_eq hiLtNb (hnaNbNat ▸ hnq) hqL) fun mPost hmPost => ?_
        dm_let; dm_jump
        refine hRecI (qCur.set iNat 0#64) mPost hiLtNb
          ⟨by simp [hqL], ?_, sep_cast hmPost (dm_sep_pull3 _ _ _ _ _).symm⟩
        rw [limbsVal_take_set_succ qCur 0#64 (by omega), hqVal]; simp
      · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_ult_false_bv hiLtNb hiLt64) ?_
        have hiEqNb : iNat = nb.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hiLtNb)
        subst hiEqNb
        refine LeanQbe.T.wp_join_group (fun _ mF => Q () mF)
          (fun _ _ mF hmF => by rw [Blocks.get_here, wp_ret]; exact hmF) ?_
        intro Jf hJf
        cases hbr : br
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hqVal
          have ⟨hdiv, hmod⟩ := hres.2 hbr
          refine wp_jnz_f rfl ?_
          rw [wp_jump]; apply hJf
          have hqEq : limbsVal (qCur.take na.toNat) = 1 := by rw [hnaNbNat]; exact hqVal
          exact hQ qCur rSub mI hqL hrL (hqEq.trans hdiv.symm) hmod.symm hmI
        · simp only [hbr, ↓reduceIte] at hqVal
          have ⟨hdiv, hmod⟩ := hres.1 hbr
          refine wp_jnz_t rfl ?_
          dm_let
          refine wp_cursor_up_loop 0 nb.toNat nb.isLt (α := List (BitVec 64))
            (fun kNat rCur' mK =>
              rCur'.length = rXs.length ∧
              limbsVal (rCur'.take kNat) = limbsVal (aXs.take kNat) ∧
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur' ⋆ R) mK)
            (fun Jk hJk => by
              dm_jump; exact hJk rSub mI (Nat.zero_le _) ⟨hrL, by simp, hmI⟩)
            ?_
          intro Jk kNat rCur' mK hkLe hkLt64 hkToNat ⟨hrL', hrVal', hmK⟩ hRecK
          rw [Blocks.get_here]; dm_let
          by_cases hkLtNb : kNat < nb.toNat
          · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_ult_true_bv hkLtNb) ?_
            dm_let
            refine wp_ld64 (i := kNat) (sep_cast hmK (dm_sep_pull1 _ _ _ _ _))
              (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
              (dm_lt_of_lt_le_eq hkLtNb (hnaNbNat ▸ hna) rfl) ?_
            dm_let
            refine wp_st64 (i := kNat) (sep_cast hmK (dm_sep_pull4 _ _ _ _ _))
              (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
              (dm_lt_of_lt_le_eq hkLtNb hnr hrL') fun mPost hmPost => ?_
            dm_let; dm_jump
            refine hRecK
              (rCur'.set kNat (aXs[kNat]'(dm_lt_of_lt_le_eq hkLtNb (hnaNbNat ▸ hna) rfl)))
              mPost hkLtNb ⟨by simp [hrL'], ?_, sep_cast hmPost (dm_sep_pull4 _ _ _ _ _).symm⟩
            rw [limbsVal_take_set_succ rCur' _ (by omega),
              limbsVal_take_succ (by omega), hrVal']
          · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_ult_false_bv hkLtNb hkLt64) ?_
            have hkEqNb : kNat = nb.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hkLtNb)
            subst hkEqNb; rw [wp_jump]; apply hJf
            have hqEq : limbsVal (qCur.take na.toNat) = 0 := by rw [hnaNbNat]; exact hqVal
            have hrEq' : limbsVal (rCur'.take nb.toNat) = aVal := by
              dsimp only [aVal]; rw [hnaNbNat]; exact hrVal'
            exact hQ qCur rCur' mK hqL hrL' (hqEq.trans hdiv.symm) (hrEq'.trans hmod.symm) hmK
    · intro Jq hJq
      cases br
      · exact wp_jnz_f rfl (by dm_jump; apply hJq; exact ⟨rfl, rfl⟩)
      · exact wp_jnz_t rfl (by dm_jump; apply hJq; exact ⟨rfl, rfl⟩)

private def inv21Target (d1 : BitVec 64) : Nat :=
  (2 ^ 128 - 1) / d1.toNat - 2 ^ 64

private theorem int_natAbs_sub_dec {a b : Nat} (h : b < a) :
    Int.natAbs (((a - 1 : Nat) : Int) - (b : Int)) < Int.natAbs ((a : Int) - (b : Int)) := by
  omega

private theorem int_natAbs_add_dec {a b : Nat} (h : a < b) :
    Int.natAbs (((a + 1 : Nat) : Int) - (b : Int)) < Int.natAbs ((a : Int) - (b : Int)) := by
  omega

private theorem div21_ql_toNat (inv u1 u0 : BitVec 64) :
    (inv * u1 + u0 + BitVec.ofNat 64 false.toNat).toNat =
      (inv.toNat * u1.toNat + u0.toNat + false.toNat) % 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem div21_r0_toNat (inv d1 u1 u0 : BitVec 64) :
    (u0 - (BitVec.ofNat 64 (inv.toNat * u1.toNat / 2 ^ 64) + u1 +
        BitVec.ofNat 64 (decide (2 ^ 64 ≤ (inv * u1).toNat + u0.toNat + false.toNat)).toNat +
        1#64) * d1).toNat =
      (2 ^ 64 -
        (inv.toNat * u1.toNat / 2 ^ 64 + u1.toNat +
          (decide (2 ^ 64 ≤ inv.toNat * u1.toNat % 2 ^ 64 + u0.toNat + false.toNat)).toNat +
          1) % 2 ^ 64 * d1.toNat % 2 ^ 64 + u0.toNat) % 2 ^ 64 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_add,
    BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_add_mod, Nat.add_mod_mod]

/-! ## 5. `inv21` Guard Loop (`divmodInv21Guard_wp`) & `d1` + Warmup (`divmodAfterEqS0_wp`) -/

private theorem divmodInv21Guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv0 : BitVec 64} {m : Mem 64}
    (hd1Ge : 2 ^ 63 ≤ d1.toNat)
    (hPost : ∀ (inv : BitVec 64), inv21Spec d1 inv →
      wp Γ Q X (divmodPostInvExpr a na b nb q r s d1 inv) m) :
    wp Γ Q X (divmodInv21GuardExpr a na b nb q r s d1 inv0) m := by
  unfold divmodInv21GuardExpr
  refine LeanQbe.T.wp_join_group
    (fun (iv : Tup Val [i64]) mB => mB = m ∧ inv21Spec d1 iv.1) ?_ ?_
  · intro _ ⟨inv, ⟨⟩⟩ mB ⟨hmEq, hinv⟩
    subst mB; dsimp only at hinv
    exact hPost inv hinv
  · intro Jbreak hJbreak
    refine wp_loop_inv
      (fun (iv : Tup Val [i64]) mL => mL = m)
      (fun (iv : Tup Val [i64]) _ => Int.natAbs ((iv.1.toNat : Int) - (inv21Target d1 : Int)))
      (fun J1 hJ1 => by rw [wp_jump]; exact hJ1 (inv0, ()) m rfl)
      ?_
    intro J1 ⟨v, ⟨⟩⟩ mL hmL hRec1
    subst mL
    have hcases := inv21_guard_cases (v := v) hd1Ge
    dsimp only at hcases
    change ((((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = true →
          inv21Target d1 < v.toNat ∧ (v - 1#64).toNat = v.toNat - 1) ∧
        ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = false →
          (0xffffffffffffffff#64 - (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1) ≠ 0#64 ∨
            d1.ule (0xffffffffffffffff#64 - v * d1) = true) →
          v.toNat < inv21Target d1 ∧ (v + 1#64).toNat = v.toNat + 1) ∧
        ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = false →
          0xffffffffffffffff#64 - (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1) = 0#64 →
          d1.ule (0xffffffffffffffff#64 - v * d1) = false →
          inv21Spec d1 v))) at hcases
    simp only [Blocks.get_here]
    refine wp_jnz_true rfl ?_
    simp only [wp_let_umulw_eq, wp_let_add_eq, lift2, Arg.val]
    refine LeanQbe.T.wp_join_group
      (fun (iv : Tup Val [i64]) mG =>
        mG = m ∧ Int.natAbs ((iv.1.toNat : Int) - (inv21Target d1 : Int)) <
          Int.natAbs ((v.toNat : Int) - (inv21Target d1 : Int)))
      ?_ ?_
    · intro _ ⟨v', ⟨⟩⟩ mG ⟨hmG, hlt⟩
      subst mG; dsimp only at hlt
      simp only [Blocks.get_here, wp_jump]
      exact hRec1 (v', ()) m hlt rfl
    · intro Js hJs
      rw [wp_let_cmp_eq]
      simp only [cast_eq, liftCmp, CmpOp.evalBits, Arg.val]
      by_cases hhi : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = true
      · refine wp_jnz_true hhi ?_
        simp only [wp_let_sub_eq, lift2, Arg.val, wp_jump]
        have ⟨hgt, hsub⟩ := hcases.1 hhi
        apply hJs
        refine ⟨rfl, ?_⟩
        dsimp only [vals, Arg.val]
        rw [show (1 : BitVec 64) = 1#64 from rfl, hsub]
        exact int_natAbs_sub_dec hgt
      · have hhiGe : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = false :=
          Bool.eq_false_iff.mpr hhi
        refine wp_jnz_false hhiGe ?_
        simp only [wp_let_sub_eq, lift2, Arg.val]
        let rHi := 0xffffffffffffffff#64 - (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)
        let rLo := 0xffffffffffffffff#64 - v * d1
        refine LeanQbe.T.wp_join_group
          (fun (_ : Tup Val []) mG2 => mG2 = m ∧ (rHi ≠ 0#64 ∨ d1.ule rLo = true))
          ?_ ?_
        · intro _ ⟨⟩ mG2 ⟨hmG2, hor⟩
          subst mG2
          have ⟨hlt, hadd⟩ := hcases.2.1 hhiGe hor
          simp only [Blocks.get_here, wp_let_add_eq, lift2, Arg.val, wp_jump]
          apply hJs
          refine ⟨rfl, ?_⟩
          dsimp only [vals, Arg.val]
          rw [show (1 : BitVec 64) = 1#64 from rfl, hadd]
          exact int_natAbs_add_dec hlt
        · intro Js1 hJs1
          rw [wp_let_cmp_eq]
          simp only [cast_eq, liftCmp, CmpOp.evalBits, Arg.val]
          by_cases hrHi0 : rHi = 0#64
          · have hgtF : (0#64 : BitVec 64).ult rHi = false := by rw [hrHi0]; rfl
            refine wp_jnz_false hgtF ?_
            rw [wp_let_cmp_eq]
            simp only [cast_eq, liftCmp, CmpOp.evalBits, Arg.val]
            by_cases hrLo : d1.ule rLo = true
            · refine wp_jnz_true hrLo ?_
              rw [wp_jump]
              exact hJs1 () m ⟨rfl, Or.inr hrLo⟩
            · have hrLoF : d1.ule rLo = false := Bool.eq_false_iff.mpr hrLo
              refine wp_jnz_false hrLoF ?_
              rw [wp_jump]
              exact hJbreak (v, ()) m ⟨rfl, hcases.2.2 hhiGe hrHi0 hrLoF⟩
          · have hgtT : (0#64 : BitVec 64).ult rHi = true := by
              rw [BitVec.ult, decide_eq_true_eq]
              exact bv64_toNat_pos_of_ne hrHi0
            refine wp_jnz_true hgtT ?_
            rw [wp_jump]
            exact hJs1 () m ⟨rfl, Or.inl hrHi0⟩

public theorem divmodAfterEqS0_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnbPos : 0 < nb.toNat) (hnb : nb.toNat ≤ bXs.length) (hbLenMax : bXs.length ≤ 2 ^ 61)
    (hbLastElem : bXs[nb.toNat - 1]'(by omega) ≠ 0#64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hPost : ∀ (d1 inv : BitVec 64),
      2 ^ 63 ≤ d1.toNat →
      d1.toNat = (limbsVal (bXs.take nb.toNat) * 2 ^ (bXs[nb.toNat - 1]'(by omega)).clz.toNat) /
        2 ^ (64 * (nb.toNat - 1)) →
      inv21Spec d1 inv →
      wp Γ Q X (divmodPostInvExpr a na b nb q r (bXs[nb.toNat - 1]'(by omega)).clz d1 inv) m) :
    wp Γ Q X (divmodAfterEqS0Expr a na b nb q r
      (bXs[nb.toNat - 1]'(by omega)) (bXs[nb.toNat - 1]'(by omega)).clz) m := by
  let bVal := limbsVal (bXs.take nb.toNat)
  let topB := bXs[nb.toNat - 1]'(by omega)
  let s := topB.clz
  have hclz := clz64_bounds_of_ne_zero hbLastElem
  have hsLt64 : s.toNat < 64 := hclz.1
  have hd1_nat_eq : ∀ (d1 : BitVec 64),
      d1.toNat = topB.toNat * 2 ^ s.toNat +
        (if s = 0#64 ∨ nb.toNat = 1 then 0
         else (bXs[nb.toNat - 2]'(by omega)).toNat / 2 ^ (64 - s.toNat)) →
      d1.toNat = (bVal * 2 ^ s.toNat) / 2 ^ (64 * (nb.toNat - 1)) := by
    intro d1 hd1Eq
    rw [hd1Eq]
    by_cases hnb1 : nb.toNat = 1
    · simp only [hnb1, or_true, ↓reduceIte, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
        Nat.pow_zero, Nat.div_one]
      have hb1 : bVal = topB.toNat := by
        dsimp only [bVal, topB]
        have h1 := limbsVal_take_succ (xs := bXs) (i := 0) (by omega)
        simp only [limbsVal_take_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
          Nat.zero_add] at h1
        have hidx : bXs[nb.toNat - 1]'(by omega) = bXs[0]'(by omega) := by congr 1; omega
        rw [hidx, hnb1, h1]
      rw [hb1]
    · by_cases hs0 : s = 0#64
      · simp only [hs0, true_or, ↓reduceIte, Nat.add_zero,
          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one]
        have hsplit := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 1) (by omega)
        rw [Nat.sub_add_cancel hnbPos] at hsplit
        have hloLt := limbsVal_take_lt_pow bXs (nb.toNat - 1)
        dsimp only [bVal, topB]
        rw [hsplit, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1))),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hloLt, Nat.zero_add]
      · have hsPos : 0 < s.toNat := by
          rcases Nat.eq_zero_or_pos s.toNat with h0 | hp
          · exact False.elim (hs0 (BitVec.eq_of_toNat_eq h0))
          · exact hp
        simp only [hs0, hnb1, or_self, ↓reduceIte]
        have hsplit1 := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 1) (by omega)
        rw [Nat.sub_add_cancel hnbPos] at hsplit1
        have hsplit2 := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 2) (by omega)
        rw [show nb.toNat - 2 + 1 = nb.toNat - 1 by omega] at hsplit2
        have hloLt := limbsVal_take_lt_pow bXs (nb.toNat - 2)
        have hpow1 : 2 ^ (64 * (nb.toNat - 1)) = 2 ^ (64 * (nb.toNat - 2)) * 2 ^ 64 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        have hpow2 : 2 ^ 64 = 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        have hmulLo : limbsVal (bXs.take (nb.toNat - 2)) * 2 ^ s.toNat <
            2 ^ (64 * (nb.toNat - 2)) * 2 ^ s.toNat :=
          Nat.mul_lt_mul_of_pos_right hloLt (Nat.two_pow_pos _)
        dsimp only [bVal, topB]
        rw [hsplit1, Nat.add_mul,
          show 2 ^ (64 * (nb.toNat - 1)) * (bXs[nb.toNat - 1]'(by omega)).toNat * 2 ^ s.toNat =
            ((bXs[nb.toNat - 1]'(by omega)).toNat * 2 ^ s.toNat) *
              2 ^ (64 * (nb.toNat - 1)) by ac_rfl,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          hsplit2, Nat.add_mul, hpow1, hpow2,
          show 2 ^ (64 * (nb.toNat - 2)) * (2 ^ (64 - s.toNat) * 2 ^ s.toNat) =
            (2 ^ (64 * (nb.toNat - 2)) * 2 ^ s.toNat) * 2 ^ (64 - s.toNat) by ac_rfl,
          ← Nat.div_div_eq_div_mul,
          show 2 ^ (64 * (nb.toNat - 2)) * (bXs[nb.toNat - 2]'(by omega)).toNat * 2 ^ s.toNat =
            (bXs[nb.toNat - 2]'(by omega)).toNat *
              (2 ^ (64 * (nb.toNat - 2)) * 2 ^ s.toNat) by ac_rfl,
          Nat.add_mul_div_right _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)),
          Nat.div_eq_of_lt hmulLo, Nat.zero_add, Nat.add_comm]
  unfold divmodAfterEqS0Expr
  refine LeanQbe.T.wp_join_group
    (fun (dv : Tup Val [i64]) mJ =>
      mJ = m ∧ 2 ^ 63 ≤ dv.1.toNat ∧
      dv.1.toNat = (bVal * 2 ^ s.toNat) / 2 ^ (64 * (nb.toNat - 1))) ?_ ?_
  · intro _ ⟨d1, ⟨⟩⟩ mJ ⟨hmEq, hd1Ge, hd1Val⟩
    subst mJ; dsimp only at hd1Ge hd1Val
    refine LeanQbe.T.wp_join_group (fun (iv : Tup Val [i64]) mJ => mJ = m) ?_ ?_
    · intro _ ⟨inv0, ⟨⟩⟩ mJ hmEq
      subst mJ
      exact divmodInv21Guard_wp hd1Ge (fun inv hinv => hPost d1 inv hd1Ge hd1Val hinv)
    · intro Jw hJw
      sym =>
        fsteps_nogrp
        · tactic =>
            refine LeanQbe.T.wp_join_group (fun (iv : Tup Val [i64]) mJ => mJ = m)
              (fun _ ⟨_, ⟨⟩⟩ mJ hmEq => by subst mJ; sym => fsteps; tactic => exact rfl) ?_
            intro Jt hJt
            sym =>
              fsteps
              · tactic => exact rfl
              · tactic => exact rfl
        · tactic =>
            have hlt : d1.toNat < 0xffffffff00000000 := by bv_omega
            intro h0
            have h0' := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0'
            change (d1.toNat / 2 ^ 32 + 1) % 2 ^ 64 = 0 at h0'
            have hdiv : d1.toNat / 2 ^ 32 < 0xffffffff := by omega
            rw [Nat.mod_eq_of_lt (by omega)] at h0'
            omega
        · tactic => exact rfl
  · intro Jd hJd
    sym =>
      fsteps_nogrp
      · tactic =>
          have hsNe : s ≠ 0#64 := by assumption
          refine LeanQbe.T.wp_join_group
            (fun (dv : Tup Val [i64]) mJ =>
              mJ = m ∧ 2 ^ 63 ≤ dv.1.toNat ∧
              dv.1.toNat = (bVal * 2 ^ s.toNat) / 2 ^ (64 * (nb.toNat - 1)))
            (fun _ ⟨dv, ⟨⟩⟩ mJ ⟨hmJ, h1, h2⟩ => by
              subst mJ; sym => fsteps; tactic => exact ⟨rfl, h1, h2⟩) ?_
          intro Jd2 hJd2
          sym =>
            fsteps_nogrp
            · tactic =>
                have hnb1 : nb.toNat = 1 := by bv_omega
                have hshl := clz64_shl_eq_mul hbLastElem
                have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
                dsimp only [topB, s] at hsMod hshl ⊢
                rw [hsMod]
                refine ⟨rfl, ?_, hd1_nat_eq (topB <<< s.toNat) ?_⟩
                · rw [hshl]; exact hclz.2.1
                · simp only [hnb1, or_true, ↓reduceIte, Nat.add_zero]; exact hshl
            · tactic =>
                have hnbGe2 : 2 ≤ nb.toNat := by bv_omega
                have hsPos : 0 < s.toNat := by
                  rcases Nat.eq_zero_or_pos s.toNat with h0 | hp
                  · exact False.elim (hsNe (BitVec.eq_of_toNat_eq h0))
                  · exact hp
                have hnb2ToNat : (nb - 2#64).toNat = nb.toNat - 2 :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ nb.toNat; omega))
                have hnb2_8 : ((nb - 2#64) * 8#64).toNat / 8 = nb.toNat - 2 := by
                  rw [bv64_mul8_toNat, hnb2ToNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mul_div_right _ (by decide)]
                have h64s : (64#64 - s).toNat = 64 - s.toNat :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change s.toNat ≤ 64; omega))
                have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
                have h64sMod : (64 - s).toNat % 64 = 64 - s.toNat := by
                  rw [show (64 : BitVec 64) = 64#64 from rfl, h64s, Nat.mod_eq_of_lt (by omega)]
                have hor :=
                  clz64_shl_or_ge_pow63 (y := bXs[nb.toNat - 2]'(by omega)) hbLastElem hsPos
                dsimp only at hor
                simp only [hnb2_8]
                change True ∧ _ ∧ _
                dsimp only [topB, s] at hsMod h64sMod hor ⊢
                rw [hsMod, h64sMod]
                refine ⟨trivial, hor.1, hd1_nat_eq _ ?_⟩
                rw [hor.2]
                have hnbNe1 : nb.toNat ≠ 1 := by omega
                simp only [hsNe, hnbNe1, or_self, ↓reduceIte]
                rfl
      · tactic =>
          have hs0 : s = 0#64 := by assumption
          have htopGe : 2 ^ 63 ≤ topB.toNat := (clz64_eq_zero_iff_ge_pow63 hbLastElem).mp hs0
          refine ⟨by rfl, htopGe, hd1_nat_eq topB ?_⟩
          simp only [hs0, true_or, ↓reduceIte,
            show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one, Nat.add_zero]

/-! ## 6. Branch `nb == 1, s == 0` (`divmodNb1S0_wp`) -/

set_option linter.unusedVariables false in
public theorem divmodNb1S0_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r d1 inv : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnb1 : nb.toNat = 1) (hna : na.toNat ≤ aXs.length) (hnq : na.toNat ≤ qXs.length)
    (hnr : nb.toNat ≤ rXs.length)
    (haLenMax : aXs.length ≤ 2 ^ 61) (hrLenMax : rXs.length ≤ 2 ^ 61)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hd1Ge : 2 ^ 63 ≤ d1.toNat) (hd1EqB : d1.toNat = limbsVal (bXs.take nb.toNat))
    (hinv : inv21Spec d1 inv)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hJs : ∀ xs mF, Q () mF → Js.1 xs mF)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodNb1S0Expr a na q r d1 inv Js) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  unfold divmodNb1S0Expr
  refine wp_loop_inv
    (fun (xs : Tup Val [i64, i64]) mL =>
      ∃ (iNat : Nat) (rem : BitVec 64) (qCur : List (BitVec 64)),
        iNat ≤ na.toNat ∧ xs.1 = rem ∧ xs.2.1 = BitVec.ofNat 64 iNat ∧
        qCur.length = qXs.length ∧
        rem.toNat < d1.toNat ∧
        limbsVal ((aXs.drop iNat).take (na.toNat - iNat)) =
          limbsVal ((qCur.drop iNat).take (na.toNat - iNat)) * d1.toNat + rem.toNat ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mL)
    (fun (xs : Tup Val [i64, i64]) _ => xs.2.1.toNat)
    (fun J1 hJ1 => by
      dm_jump; refine hJ1 (0#64, na, ()) m ⟨na.toNat, 0#64, qXs, le_refl _, rfl,
        (bv64_ofNat_toNat na).symm, rfl, by change 0 < d1.toNat; omega, by simp, hm⟩)
    ?_
  intro J1 ⟨rem, iBv, ⟨⟩⟩ mL
    ⟨iNat, rem', qCur, hiLe, hremEq, hiEq, hqL, hremLt, hInv, hmL⟩ hRec1
  dsimp only at hremEq hiEq; subst rem'; subst hiEq
  have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe na.isLt
  have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := Nat.mod_eq_of_lt hiLt64
  rw [Blocks.get_here]; dm_let
  by_cases hiPos : 0 < iNat
  · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_gt0_true_bv hiPos hiLt64) ?_
    let i' := iNat - 1
    dm_let
    refine wp_ld64 (i := i') (sep_cast hmL (dm_sep_pull1 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [dm_mul8_sub1 hiPos hiLt64])
      (Nat.lt_of_lt_of_le (Nat.sub_lt hiPos Nat.one_pos) (Nat.le_trans hiLe hna)) ?_
    let u0 := aXs[i']'(Nat.lt_of_lt_of_le (Nat.sub_lt hiPos Nat.one_pos) (Nat.le_trans hiLe hna))
    dm_let
    let ql0 := inv * rem
    let qh0 := BitVec.ofNat 64 (inv.toNat * rem.toNat / 2 ^ 64)
    let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
    let qh1 := qh0 + rem + BitVec.ofNat 64 c0.toNat
    let qh2 := qh1 + 1#64
    let r0 := u0 - qh2 * d1
    let qh3_val := if ql.ult r0 then qh2 - 1#64 else qh2
    let r1_val := if ql.ult r0 then r0 + d1 else r0
    let qh4_val := if d1.ule r1_val then qh3_val + 1#64 else qh3_val
    let r2_val := if d1.ule r1_val then r1_val - d1 else r1_val
    have hd21 : qh4_val.toNat * d1.toNat + r2_val.toNat = rem.toNat * 2 ^ 64 + u0.toNat ∧
        r2_val.toNat < d1.toNat := div21_pair_spec hd1Ge hremLt hinv
    refine LeanQbe.T.wp_join_group
      (fun (p : Tup Val [i64, i64]) m1 => m1 = mL ∧ p.1 = qh3_val ∧ p.2.1 = r1_val)
      (fun _ ⟨qh3, r1, ⟨⟩⟩ m1 ⟨hm1, hqh3, hr1⟩ => by
        subst m1; rw [Blocks.get_here]; dsimp only at hqh3 hr1; subst qh3; subst r1; dm_let
        refine LeanQbe.T.wp_join_group
          (fun (p2 : Tup Val [i64, i64]) m2 => m2 = mL ∧ p2.1 = qh4_val ∧ p2.2.1 = r2_val)
          (fun _ ⟨qh4, r2, ⟨⟩⟩ m2 ⟨hm2, hqh4, hr2⟩ => by
            subst m2; rw [Blocks.get_here]; dsimp only at hqh4 hr2; subst qh4; subst r2; dm_let
            refine wp_st64 (i := i') (sep_cast hmL (dm_sep_pull3 _ _ _ _ _))
              (by dsimp only [Arg.val]; rw [dm_mul8_sub1 hiPos hiLt64])
              (dm_lt_of_lt_le_eq
                (Nat.sub_lt hiPos Nat.one_pos) (Nat.le_trans hiLe hnq) hqL)
              fun mPost hmPost => ?_
            dm_let; dm_jump
            have hsubBv : BitVec.ofNat 64 iNat - 1 = BitVec.ofNat 64 i' :=
              dm_sub1_bv hiPos hiLt64
            refine hRec1 (r2_val, BitVec.ofNat 64 iNat - 1, ()) mPost
              (by dsimp only
                  rw [dm_sub1_toNat hiPos hiLt64, hiToNat]
                  exact Nat.sub_lt hiPos Nat.one_pos)
              ⟨i', r2_val, qCur.set i' qh4_val, by omega, rfl, hsubBv,
                by simp [hqL], hd21.2, ?_, sep_cast hmPost (dm_sep_pull3 _ _ _ _ _).symm⟩
            have haStep : limbsVal ((aXs.drop i').take (na.toNat - i')) =
                u0.toNat + 2 ^ 64 * limbsVal ((aXs.drop iNat).take (na.toNat - iNat)) := by
              have h := limbsVal_drop_set_step aXs u0 (i' := i') (iNat := iNat)
                (na := na.toNat) (by omega) hiLe hna
              rwa [List.set_getElem_self] at h
            have hqStep := limbsVal_drop_set_step qCur qh4_val (i' := i') (iNat := iNat)
              (na := na.toNat) (by omega) hiLe (by omega)
            rw [haStep, hqStep, hInv, Nat.add_mul, Nat.mul_add,
              Nat.mul_assoc, Nat.mul_comm (2 ^ 64) rem.toNat]
            have hd21' := hd21.1; omega)
          ?_
        intro Jd2 hJd2; dm_let
        by_cases hule : d1.toNat ≤ r1_val.toNat
        · have hT : d1.ule r1_val = true := by rw [BitVec.ule, decide_eq_true_eq]; exact hule
          refine wp_jnz_t (by dsimp only [Arg.val]; exact hT) ?_; dm_let; dm_jump; apply hJd2
          exact ⟨rfl, by simp only [qh4_val, hT, ↓reduceIte]; rfl,
            by simp only [r2_val, hT, ↓reduceIte]⟩
        · have hF : d1.ule r1_val = false := by
            rw [BitVec.ule, decide_eq_false_iff_not]; exact hule
          refine wp_jnz_f (by dsimp only [Arg.val]; exact hF) ?_; dm_jump; apply hJd2
          exact ⟨rfl, by simp only [qh4_val, hF, Bool.false_eq_true, ↓reduceIte],
            by simp only [r2_val, hF, Bool.false_eq_true, ↓reduceIte]⟩)
      ?_
    intro Jd1 hJd1; dm_let
    by_cases hlt : ql.toNat < r0.toNat
    · have hT : ql.ult r0 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hlt
      refine wp_jnz_t (by dsimp only [Arg.val]; exact hT) ?_; dm_let; dm_jump; apply hJd1
      exact ⟨rfl, by simp only [qh3_val, hT, ↓reduceIte]; rfl,
        by simp only [r1_val, hT, ↓reduceIte]; rfl⟩
    · have hF : ql.ult r0 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
      refine wp_jnz_f (by dsimp only [Arg.val]; exact hF) ?_; dm_jump; apply hJd1
      exact ⟨rfl, by simp only [qh3_val, hF, Bool.false_eq_true, ↓reduceIte]; rfl,
        by simp only [r1_val, hF, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_gt0_false_bv hiPos hiLt64) ?_
    have hi0 : iNat = 0 := Nat.eq_zero_of_not_pos hiPos
    subst hi0; dm_let
    refine wp_st64 (i := 0) (sep_cast hmL (dm_sep_pull4 _ _ _ _ _))
      (by dsimp only [Arg.val]; rfl) (Nat.lt_of_lt_of_le (by rw [hnb1]; exact Nat.one_pos) hnr)
      fun mPost hmPost => ?_
    rw [wp_jump]
    simp only [List.drop_zero, Nat.sub_zero] at hInv
    rw [hd1EqB] at hInv hremLt
    have hqDiv : limbsVal (qCur.take na.toNat) = aVal / bVal := by
      dsimp only [aVal]
      rw [hInv, Nat.add_comm (_ * bVal),
        Nat.add_mul_div_right _ _ hbPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
    have hrMod : limbsVal ((rXs.set 0 rem).take nb.toNat) = aVal % bVal := by
      rw [hnb1, list_take_succ_append (by rw [List.length_set]; omega)]
      simp only [List.take_zero, List.nil_append, List.getElem_set_self, limbsVal_cons,
        limbsVal_nil, Nat.mul_zero, Nat.add_zero]
      dsimp only [aVal]
      rw [hInv, Nat.add_comm (_ * bVal), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
    exact hJs _ mPost (hQ qCur (rXs.set 0 rem) mPost hqL (by simp)
      hqDiv hrMod (sep_cast hmPost (dm_sep_pull4 _ _ _ _ _).symm))

/-! ## 7. Branch `nb == 1, s > 0` (`divmodNb1SPos_wp`) -/

set_option linter.unusedVariables false in
public theorem divmodNb1SPos_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnaPos : 0 < na.toNat) (hnb1 : nb.toNat = 1)
    (hsPos : 0 < s.toNat) (hsLt64 : s.toNat < 64)
    (hna : na.toNat ≤ aXs.length) (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (haLenMax : aXs.length ≤ 2 ^ 61) (hqLenMax : qXs.length ≤ 2 ^ 61)
    (hrLenMax : rXs.length ≤ 2 ^ 61)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hd1Ge : 2 ^ 63 ≤ d1.toNat) (hd1Eq : d1.toNat = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat)
    (hinv : inv21Spec d1 inv)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hJs : ∀ xs mF, Q () mF → Js.1 xs mF)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    wp Γ Q X (divmodNb1SPosExpr a na q r s d1 inv Js) m := by
  let aVal := limbsVal (aXs.take na.toNat)
  let bVal := limbsVal (bXs.take nb.toNat)
  have h64s : (64#64 - s).toNat = 64 - s.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change s.toNat ≤ 64; omega))
  have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
  have h64sMod : (64 - s).toNat % 64 = 64 - s.toNat := by
    rw [show (64 : BitVec 64) = 64#64 from rfl, h64s, Nat.mod_eq_of_lt (by omega)]
  have hna1Eq : na - 1 = BitVec.ofNat 64 (na.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ na.toNat; exact hnaPos)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt)]
    rfl
  unfold divmodNb1SPosExpr
  dm_let
  refine wp_ld64 (i := na.toNat - 1) (sep_cast hm (dm_sep_pull1 _ _ _ _ _))
    (by dsimp only [Arg.val]; rw [hna1Eq, bv64_mul8_ofNat_eq])
    (Nat.lt_of_lt_of_le (Nat.sub_lt hnaPos Nat.one_pos) hna) ?_
  dm_let
  refine wp_loop_inv
    (fun (xs : Tup Val [i64, i64]) mL =>
      ∃ (iNat : Nat) (rem : BitVec 64) (qCur : List (BitVec 64)),
        iNat ≤ na.toNat ∧ xs.1 = rem ∧ xs.2.1 = BitVec.ofNat 64 iNat ∧
        qCur.length = qXs.length ∧
        rem.toNat < d1.toNat ∧
        (aVal * 2 ^ s.toNat) / 2 ^ (64 * iNat) =
          limbsVal ((qCur.drop iNat).take (na.toNat - iNat)) * d1.toNat + rem.toNat ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mL)
    (fun (xs : Tup Val [i64, i64]) _ => xs.2.1.toNat)
    (fun J1 hJ1 => by
      have htop := nb1_norm_top_eq aXs na.toNat s.toNat hnaPos hsPos hsLt64 hna
      have hremLt :
          ((aXs[na.toNat - 1]'(by omega)) >>> ((64 - s).toNat % 64)).toNat < d1.toNat := by
        rw [h64sMod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hdivLt :
            (aXs[na.toNat - 1]'(by omega)).toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by omega]
          exact (aXs[na.toNat - 1]'(by omega)).isLt
        have hpowLe : 2 ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      dm_jump
      refine hJ1 (_, na, ()) m ⟨na.toNat, _, qXs, le_refl _, rfl,
        (bv64_ofNat_toNat na).symm, rfl, hremLt, ?_, hm⟩
      rw [h64sMod]; simpa [aVal] using htop)
    ?_
  intro J1 ⟨rem, iBv, ⟨⟩⟩ mL
    ⟨iNat, rem', qCur, hiLe, hremEq, hiEq, hqL, hremLt, hInv, hmL⟩ hRec1
  dsimp only at hremEq hiEq; subst rem'; subst hiEq
  have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe na.isLt
  have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := Nat.mod_eq_of_lt hiLt64
  rw [Blocks.get_here]; dm_let
  by_cases hiPos : 0 < iNat
  · refine wp_jnz_t (by dsimp only [Arg.val]; exact dm_gt0_true_bv hiPos hiLt64) ?_
    let i' := iNat - 1
    dm_let
    refine wp_ld64 (i := i') (sep_cast hmL (dm_sep_pull1 _ _ _ _ _))
      (by dsimp only [Arg.val]; rw [dm_mul8_sub1 hiPos hiLt64])
      (Nat.lt_of_lt_of_le (Nat.sub_lt hiPos Nat.one_pos) (Nat.le_trans hiLe hna)) ?_
    dm_let
    let loPart : BitVec 64 :=
      if h : 0 < i' then (aXs[i' - 1]'(by omega)) >>> (64 - s.toNat) else 0#64
    refine LeanQbe.T.wp_join_group
      (fun (lp : Tup Val [i64]) m0 => m0 = mL ∧ lp.1 = loPart)
      (fun _ ⟨lp, ⟨⟩⟩ m0 ⟨hm0, hlp⟩ => by
        subst m0; rw [Blocks.get_here]; dsimp only at hlp; subst lp; dm_let
        let u0 := ((aXs[i']'(by omega)) <<< (s.toNat % 64)) ||| loPart
        have hlimb := nb1_norm_limb_eq aXs na.toNat s.toNat i' hsPos hsLt64 (by omega) hna
        rw [← hsMod] at hlimb
        let ql0 := inv * rem
        let qh0 := BitVec.ofNat 64 (inv.toNat * rem.toNat / 2 ^ 64)
        let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
        let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
        let qh1 := qh0 + rem + BitVec.ofNat 64 c0.toNat
        let qh2 := qh1 + 1#64
        let r0 := u0 - qh2 * d1
        let qh3_val := if ql.ult r0 then qh2 - 1#64 else qh2
        let r1_val := if ql.ult r0 then r0 + d1 else r0
        let qh4_val := if d1.ule r1_val then qh3_val + 1#64 else qh3_val
        let r2_val := if d1.ule r1_val then r1_val - d1 else r1_val
        have hd21 :
            qh4_val.toNat * d1.toNat + r2_val.toNat = rem.toNat * 2 ^ 64 + u0.toNat ∧
            r2_val.toNat < d1.toNat := div21_pair_spec hd1Ge hremLt hinv
        refine LeanQbe.T.wp_join_group
          (fun (p : Tup Val [i64, i64]) m1 => m1 = mL ∧ p.1 = qh3_val ∧ p.2.1 = r1_val)
          (fun _ ⟨qh3, r1, ⟨⟩⟩ m1 ⟨hm1, hqh3, hr1⟩ => by
            subst m1; rw [Blocks.get_here]; dsimp only at hqh3 hr1; subst qh3; subst r1; dm_let
            refine LeanQbe.T.wp_join_group
              (fun (p2 : Tup Val [i64, i64]) m2 =>
                m2 = mL ∧ p2.1 = qh4_val ∧ p2.2.1 = r2_val)
              (fun _ ⟨qh4, r2, ⟨⟩⟩ m2 ⟨hm2, hqh4, hr2⟩ => by
                subst m2; rw [Blocks.get_here]; dsimp only at hqh4 hr2; subst qh4; subst r2; dm_let
                refine wp_st64 (i := i') (sep_cast hmL (dm_sep_pull3 _ _ _ _ _))
                  (by dsimp only [Arg.val]; rw [dm_mul8_sub1 hiPos hiLt64])
                  (dm_lt_of_lt_le_eq
                    (Nat.sub_lt hiPos Nat.one_pos) (Nat.le_trans hiLe hnq) hqL)
                  fun mPost hmPost => ?_
                dm_let; dm_jump
                have hsubBv : BitVec.ofNat 64 iNat - 1 = BitVec.ofNat 64 i' :=
                  dm_sub1_bv hiPos hiLt64
                refine hRec1 (r2_val, BitVec.ofNat 64 iNat - 1, ()) mPost
                  (by dsimp only
                      rw [dm_sub1_toNat hiPos hiLt64, hiToNat]
                      exact Nat.sub_lt hiPos Nat.one_pos)
                  ⟨i', r2_val, qCur.set i' qh4_val, by omega, rfl, hsubBv,
                    by simp [hqL], hd21.2, ?_, sep_cast hmPost (dm_sep_pull3 _ _ _ _ _).symm⟩
                have hqStep := limbsVal_drop_set_step qCur qh4_val (i' := i')
                  (iNat := iNat) (na := na.toNat) (by omega) hiLe (by omega)
                simp only [show i' + 1 = iNat by omega, hsMod] at hlimb
                dsimp only [aVal]
                rw [hlimb, hqStep, hInv,
                  show ((aXs[i']'(by omega)) <<< s.toNat |||
                    (if h : 0 < i' then (aXs[i' - 1]'(by omega)) >>> (64 - s.toNat) else 0#64)) =
                    u0 from by simp only [u0, loPart, hsMod]]
                exact div21_spos_step_arith _ _ _ _ _ _ hd21.1)
              ?_
            intro Jd2 hJd2; dm_let
            by_cases hule : d1.toNat ≤ r1_val.toNat
            · have hT : d1.ule r1_val = true := by rw [BitVec.ule, decide_eq_true_eq]; exact hule
              refine wp_jnz_t (by dsimp only [Arg.val]; exact hT) ?_; dm_let; dm_jump; apply hJd2
              exact ⟨rfl, by simp only [qh4_val, hT, ↓reduceIte]; rfl,
                by simp only [r2_val, hT, ↓reduceIte]⟩
            · have hF : d1.ule r1_val = false := by
                rw [BitVec.ule, decide_eq_false_iff_not]; exact hule
              refine wp_jnz_f (by dsimp only [Arg.val]; exact hF) ?_; dm_jump; apply hJd2
              exact ⟨rfl, by simp only [qh4_val, hF, Bool.false_eq_true, ↓reduceIte],
                by simp only [r2_val, hF, Bool.false_eq_true, ↓reduceIte]⟩)
          ?_
        intro Jd1 hJd1; dm_let
        by_cases hlt : ql.toNat < r0.toNat
        · have hT : ql.ult r0 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hlt
          refine wp_jnz_t (by dsimp only [Arg.val]; exact hT) ?_; dm_let; dm_jump; apply hJd1
          exact ⟨rfl, by simp only [qh3_val, hT, ↓reduceIte]; rfl,
            by simp only [r1_val, hT, ↓reduceIte]; rfl⟩
        · have hF : ql.ult r0 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
          refine wp_jnz_f (by dsimp only [Arg.val]; exact hF) ?_; dm_jump; apply hJd1
          exact ⟨rfl, by simp only [qh3_val, hF, Bool.false_eq_true, ↓reduceIte]; rfl,
            by simp only [r1_val, hF, Bool.false_eq_true, ↓reduceIte]; rfl⟩)
      ?_
    intro Jt hJt; dm_let
    by_cases hi'Pos : 0 < i'
    · refine wp_jnz_t (by
          dsimp only [Arg.val]
          rw [dm_sub1_bv hiPos hiLt64]
          exact dm_gt0_true_bv hi'Pos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt64)) ?_
      dm_let
      refine wp_ld64 (i := i' - 1) (sep_cast hmL (dm_sep_pull1 _ _ _ _ _))
        (by dsimp only [Arg.val]; rw [dm_mul8_sub2 (by omega : 2 ≤ iNat) hiLt64])
        (by omega) ?_
      dm_let; dm_jump; apply hJt
      exact ⟨rfl, by simp only [h64sMod, loPart, hi'Pos, ↓reduceDIte]⟩
    · refine wp_jnz_f (by
          dsimp only [Arg.val]
          rw [dm_sub1_bv hiPos hiLt64]
          exact dm_gt0_false_bv hi'Pos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt64)) ?_
      dm_jump; apply hJt
      exact ⟨rfl, by simp only [loPart, hi'Pos, ↓reduceDIte]; rfl⟩
  · refine wp_jnz_f (by dsimp only [Arg.val]; exact dm_gt0_false_bv hiPos hiLt64) ?_
    have hi0 : iNat = 0 := Nat.eq_zero_of_not_pos hiPos
    subst hi0; dm_let
    refine wp_st64 (i := 0) (sep_cast hmL (dm_sep_pull4 _ _ _ _ _))
      (by dsimp only [Arg.val]; rfl) (Nat.lt_of_lt_of_le (by rw [hnb1]; exact Nat.one_pos) hnr)
      fun mPost hmPost => ?_
    rw [wp_jump]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.drop_zero, Nat.sub_zero] at hInv
    rw [hd1Eq] at hInv hremLt
    have ⟨hqDiv, hrMod⟩ := divmod_unnorm_exact hbPos hInv hremLt
    have hrVal :
        limbsVal ((rXs.set 0 (rem >>> (s.toNat % 64))).take nb.toNat) = aVal % bVal := by
      rw [hnb1, list_take_succ_append (by rw [List.length_set]; omega)]
      simp only [List.take_zero, List.nil_append, List.getElem_set_self, limbsVal_cons,
        limbsVal_nil, Nat.mul_zero, Nat.add_zero, hsMod, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      exact hrMod
    exact hJs _ mPost (hQ qCur (rXs.set 0 (rem >>> (s.toNat % 64))) mPost hqL
      (by simp) hqDiv hrVal (sep_cast hmPost (dm_sep_pull4 _ _ _ _ _).symm))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
