/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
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

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.BvBits
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

c0_subexpr! mulSqrExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT ]

private c0_subexpr! mulSqrOffDiagExpr from bn_mul_body at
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

private c0_subexpr! mulSqrFusedExpr from bn_mul_body at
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

/-! ## 0. Head-Only WP Combinators & Pure Arithmetic Helpers -/

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_add_eq]; exact hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_sub_eq]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_mul_eq]; exact hk

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_and_eq]; exact hk

private theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_shl_eq]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_lshr_eq]; exact hk

private theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_or_eq]; exact hk

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [LeanQbe.T.wp_let_sext_eq]; exact hk

private theorem wp_step_cmp_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.evalBits a.val b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_cmp_eq]; exact hk

private theorem wp_step_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_step_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_step_mul_add hk)

private theorem wp_step_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {j : Cont ts} {args : Tup (Arg Val) ts} (h : j (vals args) m) :
    wp Γ Q X (.jump j args) m := by
  rw [wp_jump]; exact h

private theorem wp_step_cmp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = true) (ht : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp_i64 (wp_jnz_true hc ht)

private theorem wp_step_cmp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = false) (hf : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp_i64 (wp_jnz_false hc hf)

private theorem wp_load_a_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m :=
  wp_load_array64_2 haddr hi hm hk

private theorem wp_load_o_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m :=
  wp_load_array64 (R := array64 a aXs ⋆ R) haddr hi hm hk

private theorem wp_store_o_sq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ R) haddr hi hm hk

private theorem wp_ma_load_a {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + idx.val * c.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .load i64 (.var q.1) k) m :=
  wp_step_mul_add (wp_load_a_sq haddr hi hm hk)

private theorem wp_ama_load_a {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + (x.val + y.val) * c.val = a + BitVec.ofNat 64 (8 * i))
    (hi : i < aXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .load i64 (.var r.1) k) m :=
  wp_step_add_mul_add (wp_load_a_sq haddr hi hm hk)

private theorem wp_ma_load_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + idx.val * c.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .load i64 (.var q.1) k) m :=
  wp_step_mul_add (wp_load_o_sq haddr hi hm hk)

private theorem wp_ama_load_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + (x.val + y.val) * c.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .load i64 (.var r.1) k) m :=
  wp_step_add_mul_add (wp_load_o_sq haddr hi hm hk)

private theorem wp_ma_store_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v idx c base : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : base.val + idx.val * c.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .store v (.var q.1) k) m :=
  wp_step_mul_add (wp_store_o_sq haddr hi hm hk)

private theorem wp_ama_store_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v x y c base : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : base.val + (x.val + y.val) * c.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .store v (.var r.1) k) m :=
  wp_step_add_mul_add (wp_store_o_sq haddr hi hm hk)

private theorem wp_fused_shifts {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w0 w1 sh : Arg Val i64} {s1 s63 : Arg Val (.bits 32)}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (w0.val <<< ((s1.val.signExtend 64).toNat % 64) ||| sh.val, ())
         (w1.val <<< ((s1.val.signExtend 64).toNat % 64) |||
            w0.val >>> ((s63.val.signExtend 64).toNat % 64), ())
         (w1.val >>> ((s63.val.signExtend 64).toNat % 64), ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.sext 32 64) (s1, ())) fun p1 =>
       .let_ (Op.mk (.shl i64) (w0, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.or i64) (.var p2.1, sh, ())) fun p3 =>
       .let_ (Op.mk (.sext 32 64) (s1, ())) fun p4 =>
       .let_ (Op.mk (.shl i64) (w1, .var p4.1, ())) fun p5 =>
       .let_ (Op.mk (.sext 32 64) (s63, ())) fun p6 =>
       .let_ (Op.mk (.lshr i64) (w0, .var p6.1, ())) fun p7 =>
       .let_ (Op.mk (.or i64) (.var p5.1, .var p7.1, ())) fun p8 =>
       .let_ (Op.mk (.sext 32 64) (s63, ())) fun p9 =>
       .let_ (Op.mk (.lshr i64) (w1, .var p9.1, ())) fun p10 =>
       k p3 p8 p10) m :=
  wp_step_sext32_64 (wp_step_shl_i64 (wp_step_or_i64
    (wp_step_sext32_64 (wp_step_shl_i64 (wp_step_sext32_64 (wp_step_lshr_i64 (wp_step_or_i64
      (wp_step_sext32_64 (wp_step_lshr_i64 hk)))))))))

private theorem wp_mul2_load_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {c2 idx c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + (c2.val * idx.val) * c8.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (c2, idx, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c8, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .load i64 (.var r.1) k) m :=
  wp_step_mul_i64 (wp_ma_load_o haddr hi hm hk)

private theorem wp_mul2_add1_load_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {c2 idx c1 c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : base.val + (c2.val * idx.val + c1.val) * c8.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (c2, idx, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var p.1, c1, ())) fun q =>
      .let_ (Op.mk (.mul i64) (.var q.1, c8, ())) fun r =>
      .let_ (Op.mk (.add i64) (base, .var r.1, ())) fun s =>
      .load i64 (.var s.1) k) m :=
  wp_step_mul_i64 (wp_ama_load_o haddr hi hm hk)

private theorem wp_mul2_store_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v c2 idx c8 base : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : base.val + (c2.val * idx.val) * c8.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (c2, idx, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c8, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .store v (.var r.1) k) m :=
  wp_step_mul_i64 (wp_ma_store_o haddr hi hm hk)

private theorem wp_mul2_add1_store_o {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v c2 idx c1 c8 base : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : base.val + (c2.val * idx.val + c1.val) * c8.val = out + BitVec.ofNat 64 (8 * i))
    (hi : i < outXs.length) (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (c2, idx, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var p.1, c1, ())) fun q =>
      .let_ (Op.mk (.mul i64) (.var q.1, c8, ())) fun r =>
      .let_ (Op.mk (.add i64) (base, .var r.1, ())) fun s =>
      .store v (.var s.1) k) m :=
  wp_step_mul_i64 (wp_ama_store_o haddr hi hm hk)

private theorem wp_ama_mul1_limb {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {ia io : Nat} {kBv d c8 src dst mulv cyIn : Arg Val i64} {cIn : Arg Val .bool}
    {k : Tup Val [i64, i64] → Tup Val [i64, .bool] → Expr Val Cont [i64]}
    (ha : src.val + (kBv.val + d.val) * c8.val = a + BitVec.ofNat 64 (8 * ia))
    (ho : dst.val + (kBv.val + d.val) * c8.val = out + BitVec.ofNat 64 (8 * io))
    (hia : ia < aXs.length) (hio : io < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ lo hi s c,
      hi.toNat * 2 ^ 64 + lo.toNat = (aXs[ia]'hia).toNat * mulv.val.toNat →
      c.toNat * 2 ^ 64 + s.toNat = lo.toNat + cyIn.val.toNat + cIn.val.toNat →
      ∀ m', (array64 out (outXs.set io s) ⋆ (array64 a aXs ⋆ R)) m' →
        wp Γ Q X (k (lo, hi, ()) (s, c, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (kBv, d, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, c8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (src, .var p2.1, ())) fun p3 =>
       .load i64 (.var p3.1) fun av =>
       .let_ (Op.mk (.umulw 64) (.var av, mulv, ())) fun pm =>
       .let_ (Op.mk (.addc 64) (.var pm.1, cyIn, cIn, ())) fun pa =>
       .let_ (Op.mk (.add i64) (kBv, d, ())) fun q1 =>
       .let_ (Op.mk (.mul i64) (.var q1.1, c8, ())) fun q2 =>
       .let_ (Op.mk (.add i64) (dst, .var q2.1, ())) fun q3 =>
       .store (.var pa.1) (.var q3.1) (k pm pa)) m :=
  wp_ama_load_a ha hia hm <|
    wp_umulw_mk _ _ _ fun lo hi hmul =>
      wp_addc_mk _ _ _ _ fun s c hadd =>
        wp_ama_store_o ho hio hm fun m' hm' => hk lo hi s c hmul hadd m' hm'

private theorem wp_ama_addmul_limb {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a : BitVec 64} {outXs aXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {ia io : Nat} {kBv d c8 src dst mulv cyIn : Arg Val i64} {oxIn cxIn : Arg Val .bool}
    {k : Tup Val [i64, i64] → Tup Val [i64, .bool] → Tup Val [i64, .bool] → Expr Val Cont [i64]}
    (ha : src.val + (kBv.val + d.val) * c8.val = a + BitVec.ofNat 64 (8 * ia))
    (ho : dst.val + (kBv.val + d.val) * c8.val = out + BitVec.ofNat 64 (8 * io))
    (hia : ia < aXs.length) (hio : io < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ R)) m)
    (hk : ∀ lo hi t ox o cx,
      hi.toNat * 2 ^ 64 + lo.toNat = (aXs[ia]'hia).toNat * mulv.val.toNat →
      ox.toNat * 2 ^ 64 + t.toNat = lo.toNat + cyIn.val.toNat + oxIn.val.toNat →
      cx.toNat * 2 ^ 64 + o.toNat = (outXs[io]'hio).toNat + t.toNat + cxIn.val.toNat →
      ∀ m', (array64 out (outXs.set io o) ⋆ (array64 a aXs ⋆ R)) m' →
        wp Γ Q X (k (lo, hi, ()) (t, ox, ()) (o, cx, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (kBv, d, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, c8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (src, .var p2.1, ())) fun p3 =>
       .load i64 (.var p3.1) fun av =>
       .let_ (Op.mk (.umulw 64) (.var av, mulv, ())) fun pm =>
       .let_ (Op.mk (.addc 64) (.var pm.1, cyIn, oxIn, ())) fun pt =>
       .let_ (Op.mk (.add i64) (kBv, d, ())) fun q1 =>
       .let_ (Op.mk (.mul i64) (.var q1.1, c8, ())) fun q2 =>
       .let_ (Op.mk (.add i64) (dst, .var q2.1, ())) fun q3 =>
       .load i64 (.var q3.1) fun ov =>
       .let_ (Op.mk (.addc 64) (.var ov, .var pt.1, cxIn, ())) fun po =>
       .let_ (Op.mk (.add i64) (kBv, d, ())) fun r1 =>
       .let_ (Op.mk (.mul i64) (.var r1.1, c8, ())) fun r2 =>
       .let_ (Op.mk (.add i64) (dst, .var r2.1, ())) fun r3 =>
       .store (.var po.1) (.var r3.1) (k pm pt po)) m :=
  wp_ama_load_a ha hia hm <|
    wp_umulw_mk _ _ _ fun lo hi hmul =>
      wp_addc_mk _ _ _ _ fun t ox ht =>
        wp_ama_load_o ho hio hm <|
          wp_addc_mk _ _ _ _ fun o cx ho' =>
            wp_ama_store_o ho hio hm fun m' hm' => hk lo hi t ox o cx hmul ht ho' m' hm'

private theorem wp_step_add_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {j : Cont ts} {args : Tup Val [i64] → Tup (Arg Val) ts}
    (h : j (vals (args (a.val + b.val, ()))) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p => .jump j (args p)) m :=
  wp_step_add_i64 (wp_step_jump h)

private theorem sub_mod4_dvd4 (n : Nat) : (n - n % 4) % 4 = 0 := by
  have h := Nat.div_add_mod n 4
  have hsub : n - n % 4 = 4 * (n / 4) := Nat.sub_eq_of_eq_add h.symm
  rw [hsub]; exact Nat.mul_mod_right 4 (n / 4)

private theorem add4_le_of_dvd4 {k n : Nat} (hlt : k < n) (hk : k % 4 = 0) (hn : n % 4 = 0) :
    k + 4 ≤ n := by
  have h1 := Nat.div_add_mod k 4; rw [hk, Nat.add_zero] at h1
  have h2 := Nat.div_add_mod n 4; rw [hn, Nat.add_zero] at h2
  have hlt' : k / 4 < n / 4 := Nat.lt_of_mul_lt_mul_left (h1.symm ▸ h2.symm ▸ hlt)
  rw [← h1, ← h2, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left 4 hlt'

private theorem add_le_of_le_sub_sub {si a na : Nat} (hsi : si + 1 ≤ na)
    (h : a ≤ na - 1 - si) : si + 1 + a ≤ na := by
  rw [Nat.sub_sub, Nat.add_comm 1 si] at h
  exact Nat.add_comm a (si + 1) ▸ Nat.add_le_of_le_sub hsi h

private theorem add_lt_of_lt_sub_sub {si a na : Nat} (h : a < na - 1 - si) :
    si + 1 + a < na := by
  rw [Nat.sub_sub, Nat.add_comm 1 si] at h
  have hpos : 0 < na - (si + 1) := Nat.lt_of_le_of_lt (Nat.zero_le a) h
  have hsi : si + 1 ≤ na := Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  exact Nat.add_lt_of_lt_sub' h

private theorem si_add4_le_a {si k r4 na aLen : Nat} (hsi : si + 1 ≤ na) (hna : na ≤ aLen)
    (hr4 : r4 ≤ na - 1 - si) (hk4 : k + 4 ≤ r4) : si + 1 + k + 4 ≤ aLen := by
  rw [Nat.add_assoc (si + 1) k 4]
  exact Nat.le_trans (add_le_of_le_sub_sub hsi (Nat.le_trans hk4 hr4)) hna

private theorem two_si_add4_le_out {si k r4 na outLen : Nat} (hsi : si + 1 ≤ na)
    (hnout : na + na ≤ outLen) (hr4 : r4 ≤ na - 1 - si) (hk4 : k + 4 ≤ r4) :
    2 * si + 1 + k + 4 ≤ outLen := by
  have h1 : si + 1 + (k + 4) ≤ na := add_le_of_le_sub_sub hsi (Nat.le_trans hk4 hr4)
  have h2 : 2 * si + 1 + k + 4 = si + (si + 1 + (k + 4)) := by
    rw [Nat.two_mul, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [h2]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_succ si) hsi) h1) hnout

private theorem row0_add4_le {k l4 na lLen : Nat} (hna : 1 ≤ na) (hl : na ≤ lLen)
    (hl4 : l4 ≤ na - 1) (hk4 : k + 4 ≤ l4) : k + 1 + 4 ≤ lLen := by
  have h1 : k + 1 + 4 = (k + 4) + 1 := Nat.add_right_comm k 1 4
  rw [h1]
  exact Nat.le_trans (Nat.add_le_of_le_sub hna (Nat.le_trans hk4 hl4)) hl

private theorem row0_tail_lt {k na lLen : Nat} (hl : na ≤ lLen) (hk : k < na - 1) :
    k + 1 < lLen :=
  Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub hk) hl

private theorem tail_add1_a {si k na aLen : Nat} (hna : na ≤ aLen)
    (hk : k < na - 1 - si) : si + 1 + k < aLen :=
  Nat.lt_of_lt_of_le (add_lt_of_lt_sub_sub hk) hna

private theorem tail_add1_o {si k na outLen : Nat} (hnout : na + na ≤ outLen)
    (hk : k < na - 1 - si) : 2 * si + 1 + k < outLen := by
  have h1 : si + 1 + k < na := add_lt_of_lt_sub_sub hk
  have hsi : si < na := Nat.lt_of_le_of_lt (Nat.le_add_right si (1 + k))
    (Nat.add_assoc si 1 k ▸ h1)
  have h2 : 2 * si + 1 + k = si + (si + 1 + k) := by
    rw [Nat.two_mul, Nat.add_assoc si si 1, Nat.add_assoc si (si + 1) k]
  rw [h2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt hsi) h1) hnout

private theorem tail_o_le_m {si k r na : Nat} (hr : r = na - 1 - si) (hk : k < r) :
    2 * si + 1 + k < si + na := by
  have h1 : si + 1 + k < na := add_lt_of_lt_sub_sub (hr ▸ hk)
  have h2 : 2 * si + 1 + k = si + (si + 1 + k) := by
    rw [Nat.two_mul, Nat.add_assoc si si 1, Nat.add_assoc si (si + 1) k]
  rw [h2]
  exact Nat.add_lt_add_left h1 si

private theorem add4_o_le_m {si k r4 na : Nat} (hsi : si + 1 ≤ na) (hr4 : r4 ≤ na - 1 - si)
    (hk4 : k + 4 ≤ r4) : 2 * si + 1 + k + 3 < si + na := by
  have h1 : si + 1 + (k + 4) ≤ na := add_le_of_le_sub_sub hsi (Nat.le_trans hk4 hr4)
  have h2 : 2 * si + 1 + k + 3 + 1 = si + (si + 1 + (k + 4)) := by
    rw [Nat.two_mul, Nat.add_assoc si si 1, Nat.add_assoc si (si + 1) k,
      Nat.add_assoc si (si + 1 + k) 3, Nat.add_assoc si (si + 1 + k + 3) 1,
      Nat.add_assoc (si + 1) k 3, Nat.add_assoc (si + 1) (k + 3) 1, Nat.add_assoc k 3 1]
  exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, h2]; exact Nat.add_le_add_left h1 si)

private theorem nat_lt_eq {a b n : Nat} (heq : b = n) (h : a < n) : a < b := heq ▸ h
private theorem add4_dvd4 {k : Nat} (h : k % 4 = 0) : (k + 4) % 4 = 0 := by
  rw [Nat.add_mod_right]; exact h

private theorem add4_lt64_of_le {si k r4 na : Nat} (hk4 : k + 4 ≤ r4)
    (hr4 : r4 ≤ na - 1 - si) (hsum64 : na + na < 2 ^ 64) : k + 4 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hk4 hr4)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right na na)))) hsum64

private theorem add4_drop_lt {r4 na si k : Nat} (hsi : si + 1 ≤ na) (hr4 : r4 ≤ na - 1 - si)
    (hk4 : k + 4 ≤ r4) : si + 1 + (k + 4) ≤ na :=
  add_le_of_le_sub_sub hsi (Nat.le_trans hk4 hr4)

private theorem row0_add4_lt64 {k l4 na : Nat} (hk4 : k + 4 ≤ l4) (hl4 : l4 ≤ na - 1)
    (hsum64 : na + na < 2 ^ 64) : k + 4 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hk4 hl4)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right na na))) hsum64

private theorem row0_tail_drop {k na : Nat} (hk : k < na - 1) : 1 + (k + 1) ≤ na := by
  rw [Nat.add_comm 1 (k + 1)]
  exact Nat.add_lt_of_lt_sub hk

private theorem tail_drop_lt {si k na : Nat} (hk : k < na - 1 - si) : si + 1 + k < na :=
  add_lt_of_lt_sub_sub hk

private theorem si_na_le_out {si na outLen l : Nat} (hlen : l = outLen)
    (hsi : si + 1 < na) (hnout : na + na ≤ outLen) : si + na ≤ l :=
  hlen ▸ Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_succ_lt hsi)) na) hnout

private theorem row0_add4_drop {k l4 na : Nat} (hna : 1 ≤ na) (hl4 : l4 ≤ na - 1)
    (hk4 : k + 4 ≤ l4) : 1 + (k + 4) ≤ na := by
  rw [Nat.add_comm 1 (k + 4)]
  exact Nat.add_le_of_le_sub hna (Nat.le_trans hk4 hl4)

private theorem sub_add4_lt_sub {k r4 : Nat} (hk4 : k + 4 ≤ r4) : r4 - (k + 4) < r4 - k :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hk4)
    (Nat.lt_add_of_pos_right (by decide : 0 < 4))

private theorem ne_succ0 (x : Nat) : x ≠ x + 1 := Nat.ne_of_lt (Nat.lt_succ_self x)
private theorem ne_succ1 (x : Nat) : x ≠ x + 2 :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
private theorem ne_succ2 (x : Nat) : x + 1 ≠ x + 2 := Nat.ne_of_lt (Nat.lt_succ_self (x + 1))
private theorem ne_succ30 (x : Nat) : x ≠ x + 3 :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
private theorem ne_succ31 (x : Nat) : x + 1 ≠ x + 3 :=
  Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) x)
private theorem ne_succ32 (x : Nat) : x + 2 ≠ x + 3 := Nat.ne_of_lt (Nat.lt_succ_self (x + 2))

private theorem eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnot)

private theorem sub_succ_lt_sub {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)

private theorem two_mul_sub1_eq (n : Nat) (h : 1 ≤ n) : 2 * n - 1 = (n - 1) + n := by
  rw [Nat.two_mul, Nat.sub_add_comm h]

private theorem two_mul_sub1_lt {n l : Nat} (hpos : 1 ≤ n) (hle : n + n ≤ l) : 2 * n - 1 < l := by
  have h1 : 2 * n - 1 < 2 * n := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide)
    (Nat.mul_le_mul_left 2 hpos)) (by decide)
  exact Nat.lt_of_lt_of_le h1 (Nat.two_mul n ▸ hle)

private theorem two_mul_lt_add {i n l : Nat} (hi : i < n) (hle : n + n ≤ l) : 2 * i < l := by
  rw [Nat.two_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add hi hi) hle

private theorem two_mul_add1_lt {i n l : Nat} (hi : i < n) (hle : n + n ≤ l) : 2 * i + 1 < l := by
  have h1 : 2 * i + 1 < 2 * n := by
    rw [Nat.two_mul, Nat.two_mul, Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le hi (Nat.succ_le_of_lt hi)
  exact Nat.lt_of_lt_of_le h1 (Nat.two_mul n ▸ hle)

/-! ## 1. Address & Algebraic Helpers for `mulSqr_wp` -/

private theorem bv64_plus8_add (base : BitVec 64) (k : Nat) :
    (base + 8#64) + BitVec.ofNat 64 k * 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [bv64_mul8_ofNat_eq, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv64_ofNat_add_eq, Nat.add_comm 8 (8 * k), ← Nat.mul_succ]

private theorem bv64_plus8_add_d (base : BitVec 64) (k d : Nat) :
    (base + 8#64) + (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (k + d + 1)) := by
  rw [bv64_ofNat_add_eq, bv64_plus8_add]

private theorem bv64_off_si1 (base : BitVec 64) (si k : Nat) :
    (base + 8#64 * (BitVec.ofNat 64 si + 1#64)) + BitVec.ofNat 64 k * 8#64 =
      base + BitVec.ofNat 64 (8 * (si + 1 + k)) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq,
    bv64_8_mul_ofNat_eq, bv64_mul8_ofNat_eq, BitVec.add_assoc, bv64_ofNat_add_eq, ← Nat.mul_add]

private theorem bv64_off_si1_d (base : BitVec 64) (si k d : Nat) :
    (base + 8#64 * (BitVec.ofNat 64 si + 1#64)) + (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (si + 1 + k + d)) := by
  rw [bv64_ofNat_add_eq k d, bv64_off_si1, Nat.add_assoc (si + 1) k d]

private theorem bv64_off_2si1 (base : BitVec 64) (si k : Nat) :
    (base + 8#64 * (2#64 * BitVec.ofNat 64 si + 1#64)) + BitVec.ofNat 64 k * 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * si + 1 + k)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq,
    bv64_8_mul_ofNat_eq, bv64_mul8_ofNat_eq, BitVec.add_assoc, bv64_ofNat_add_eq, ← Nat.mul_add]

private theorem bv64_off_2si1_d (base : BitVec 64) (si k d : Nat) :
    (base + 8#64 * (2#64 * BitVec.ofNat 64 si + 1#64)) +
        (BitVec.ofNat 64 k + BitVec.ofNat 64 d) * 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * si + 1 + k + d)) := by
  rw [bv64_ofNat_add_eq k d, bv64_off_2si1, Nat.add_assoc (2 * si + 1) k d]

private theorem bv64_2si_mul8 (si : Nat) :
    (2#64 * BitVec.ofNat 64 si) * 8#64 = BitVec.ofNat 64 (8 * (2 * si)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq, bv64_mul8_ofNat_eq]

private theorem bv64_2si1_mul8 (si : Nat) :
    (2#64 * BitVec.ofNat 64 si + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (2 * si + 1)) := by
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_mul_eq,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add_eq, bv64_mul8_ofNat_eq]

private theorem sqr_row0_step {step outP aP m0 carry s cy aj k : Nat}
    (hInv : outP + 2 ^ (64 * (k + 1)) * carry = 2 ^ 64 * (m0 * aP))
    (hStep : s + 2 ^ (64 * step) * cy = aj * m0 + carry) :
    (outP + 2 ^ (64 * (k + 1)) * s) + 2 ^ (64 * (k + 1 + step)) * cy =
      2 ^ 64 * (m0 * (aP + 2 ^ (64 * k) * aj)) := by
  have hp1 : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
  have hp2 : 2 ^ (64 * (k + 1 + step)) = 2 ^ (64 * (k + 1)) * 2 ^ (64 * step) := by
    rw [Nat.mul_add 64 (k + 1) step, Nat.pow_add]
  calc (outP + 2 ^ (64 * (k + 1)) * s) + 2 ^ (64 * (k + 1 + step)) * cy
      = outP + (2 ^ (64 * (k + 1)) * s + 2 ^ (64 * (k + 1)) * (2 ^ (64 * step) * cy)) := by
        rw [hp2, Nat.add_assoc, Nat.mul_assoc]
    _ = outP + 2 ^ (64 * (k + 1)) * (s + 2 ^ (64 * step) * cy) := by rw [← Nat.mul_add]
    _ = outP + 2 ^ (64 * (k + 1)) * (aj * m0 + carry) := by rw [hStep]
    _ = (outP + 2 ^ (64 * (k + 1)) * carry) + 2 ^ (64 * (k + 1)) * (aj * m0) := by
        rw [Nat.mul_add, Nat.add_comm (2 ^ (64 * (k + 1)) * (aj * m0)), ← Nat.add_assoc]
    _ = 2 ^ 64 * (m0 * aP) + 2 ^ 64 * (m0 * (2 ^ (64 * k) * aj)) := by
        rw [hInv, hp1, Nat.mul_comm aj m0, Nat.mul_assoc (2 ^ 64),
          Nat.mul_left_comm (2 ^ (64 * k)) m0 aj]
    _ = 2 ^ 64 * (m0 * (aP + 2 ^ (64 * k) * aj)) := by rw [← Nat.mul_add, ← Nat.mul_add]

private theorem sqr_addmul_step {step outPre outNew offPrev carry cy ai cur o aj aPre si k : Nat}
    (hSwap : outNew + 2 ^ (64 * (2 * si + 1 + k)) * cur =
      outPre + 2 ^ (64 * (2 * si + 1 + k)) * o)
    (hStep : o + 2 ^ (64 * step) * cy = cur + aj * ai + carry)
    (hInv : outPre + 2 ^ (64 * (2 * si + 1 + k)) * carry =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * aPre)) :
    outNew + 2 ^ (64 * (2 * si + 1 + (k + step))) * cy =
      offPrev + 2 ^ (64 * (2 * si + 1)) * (ai * (aPre + 2 ^ (64 * k) * aj)) := by
  let W0 := 2 ^ (64 * (2 * si + 1))
  let W := 2 ^ (64 * (2 * si + 1 + k))
  have hp1 : 2 ^ (64 * (2 * si + 1 + (k + step))) = W * 2 ^ (64 * step) := by
    rw [← Nat.add_assoc (2 * si + 1) k step, Nat.mul_add 64 _ step, Nat.pow_add]
  have hp2 : W = W0 * 2 ^ (64 * k) := by dsimp only [W, W0]; rw [Nat.mul_add, Nat.pow_add]
  apply Nat.add_right_cancel (m := W * cur)
  calc (outNew + 2 ^ (64 * (2 * si + 1 + (k + step))) * cy) + W * cur
      = (outNew + W * cur) + W * (2 ^ (64 * step) * cy) := by
        rw [hp1, Nat.mul_assoc W, Nat.add_right_comm]
    _ = outPre + W * (o + 2 ^ (64 * step) * cy) := by
        rw [hSwap, Nat.add_assoc, ← Nat.mul_add]
    _ = outPre + (W * cur + W * (aj * ai) + W * carry) := by
        rw [hStep, Nat.mul_add, Nat.mul_add]
    _ = (outPre + W * carry) + W * (aj * ai) + W * cur := by
        rw [Nat.add_comm (W * cur + W * (aj * ai)), ← Nat.add_assoc,
          Nat.add_assoc (outPre + W * carry), Nat.add_comm (W * cur), ← Nat.add_assoc]
    _ = offPrev + (W0 * (ai * aPre) + W0 * (ai * (2 ^ (64 * k) * aj))) + W * cur := by
        rw [hInv, hp2, Nat.mul_comm aj ai, Nat.mul_assoc W0,
          Nat.mul_left_comm (2 ^ (64 * k)) ai aj, Nat.add_assoc offPrev]
    _ = (offPrev + W0 * (ai * (aPre + 2 ^ (64 * k) * aj))) + W * cur := by
        rw [← Nat.mul_add W0, ← Nat.mul_add ai]

private theorem sqr_fused_inv_step {outP offP diagP ai s0 s1 w0 w1 : Nat}
    {cy0 cy2 sh0 sh2 si : Nat}
    (hInv : outP + (cy0 + sh0) * 2 ^ (64 * (2 * si)) = 2 * offP + diagP)
    (hStep : (s0 + 2 ^ 64 * s1) + (cy2 + sh2) * 2 ^ 128 =
      2 * (w0 + 2 ^ 64 * w1) + ai * ai + (cy0 + sh0)) :
    (outP + 2 ^ (64 * (2 * si)) * s0 + 2 ^ (64 * (2 * si + 1)) * s1) +
        (cy2 + sh2) * 2 ^ (64 * (2 * (si + 1))) =
      2 * (offP + 2 ^ (64 * (2 * si)) * w0 + 2 ^ (64 * (2 * si + 1)) * w1) +
        (diagP + 2 ^ (64 * (2 * si)) * (ai * ai)) := by
  let W := 2 ^ (64 * (2 * si))
  have hp1 : 2 ^ (64 * (2 * si + 1)) = W * 2 ^ 64 := by rw [Nat.mul_add, Nat.pow_add]
  have hp2 : 2 ^ (64 * (2 * (si + 1))) = W * 2 ^ 128 := by
    rw [Nat.mul_add 2 si 1, Nat.mul_add 64, Nat.pow_add]
  calc (outP + W * s0 + 2 ^ (64 * (2 * si + 1)) * s1) +
        (cy2 + sh2) * 2 ^ (64 * (2 * (si + 1)))
      = outP + W * ((s0 + 2 ^ 64 * s1) + (cy2 + sh2) * 2 ^ 128) := by
        rw [hp1, hp2, Nat.mul_comm (cy2 + sh2) (W * 2 ^ 128),
          Nat.mul_assoc W (2 ^ 128) (cy2 + sh2), Nat.mul_comm (2 ^ 128) (cy2 + sh2),
          Nat.mul_assoc W (2 ^ 64) s1, Nat.add_assoc outP, Nat.add_assoc outP,
          ← Nat.mul_add W, ← Nat.mul_add W]
    _ = outP + (W * (2 * (w0 + 2 ^ 64 * w1)) + W * (ai * ai) + (cy0 + sh0) * W) := by
        rw [hStep, Nat.mul_add, Nat.mul_add, Nat.mul_comm W (cy0 + sh0)]
    _ = (outP + (cy0 + sh0) * W) + 2 * (W * w0 + W * 2 ^ 64 * w1) + W * (ai * ai) := by
        rw [Nat.add_comm (W * (2 * (w0 + 2 ^ 64 * w1)) + W * (ai * ai)),
          ← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_left_comm W 2,
          Nat.mul_add W w0, ← Nat.mul_assoc W (2 ^ 64) w1]
    _ = 2 * (offP + W * w0 + 2 ^ (64 * (2 * si + 1)) * w1) + (diagP + W * (ai * ai)) := by
        rw [hInv, hp1, Nat.add_right_comm (2 * offP) diagP, ← Nat.mul_add 2,
          Nat.add_assoc (2 * _), ← Nat.add_assoc offP]

private theorem drop_eq_getElem2 {xs ys : List (BitVec 64)} {k : Nat}
    (hlen : xs.length = ys.length) (hk : k + 1 < xs.length) (hdrop : xs.drop k = ys.drop k) :
    xs[k]'(Nat.lt_of_succ_lt hk) = ys[k]'(hlen ▸ Nat.lt_of_succ_lt hk) ∧
      xs[k + 1]'hk = ys[k + 1]'(hlen ▸ hk) := by
  have hk0 : k < xs.length := Nat.lt_of_succ_lt hk
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun l => l[0]?) hdrop
    rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem (hlen ▸ hk0)] at h
    exact Option.some.inj h
  · have h := congrArg (fun l => l[1]?) hdrop
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen ▸ hk)] at h
    exact Option.some.inj h

private theorem set2_drop_succ2 {xs : List (BitVec 64)} {k : Nat} (v0 v1 : BitVec 64) :
    ((xs.set k v0).set (k + 1) v1).drop (k + 2) = xs.drop (k + 2) := by
  have h1 : k + 1 < k + 2 := Nat.add_lt_add_left (by decide : 1 < 2) k
  have h2 : k < k + 2 := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  rw [List.drop_set_of_lt h1, List.drop_set_of_lt h2]

private theorem limbsVal_drop_take_succ {xs : List (BitVec 64)} {n off k : Nat}
    (h : off + k < n) (hn : n ≤ xs.length) :
    limbsVal (((xs.take n).drop off).take (k + 1)) =
      limbsVal (((xs.take n).drop off).take k) +
        2 ^ (64 * k) * (xs[off + k]'(Nat.lt_of_lt_of_le h hn)).toNat := by
  have hlen : ((xs.take n).drop off).length = n - off := by
    rw [List.length_drop, List.length_take_of_le hn]
  have hk : k < ((xs.take n).drop off).length :=
    hlen ▸ Nat.lt_sub_of_add_lt (Nat.add_comm off k ▸ h)
  rw [limbsVal_take_succ hk, List.getElem_drop, List.getElem_take]

private theorem limbsVal_drop_take_add4 {xs : List (BitVec 64)} {n off k : Nat}
    (h : off + k + 4 ≤ n) (hn : n ≤ xs.length) :
    limbsVal (((xs.take n).drop off).take (k + 4)) =
      limbsVal (((xs.take n).drop off).take k) + 2 ^ (64 * k) *
        limbsVal [xs[off + k]'(lt_add4_0 (Nat.le_trans h hn)),
                  xs[off + k + 1]'(lt_add4_1 (Nat.le_trans h hn)),
                  xs[off + k + 2]'(lt_add4_2 (Nat.le_trans h hn)),
                  xs[off + k + 3]'(lt_add4_3 (Nat.le_trans h hn))] := by
  have hlen : ((xs.take n).drop off).length = n - off := by
    rw [List.length_drop, List.length_take_of_le hn]
  have hk4 : k + 4 ≤ ((xs.take n).drop off).length :=
    hlen ▸ Nat.le_sub_of_add_le' (Nat.add_assoc off k 4 ▸ h)
  rw [limbsVal_take_add4 ((xs.take n).drop off) hk4]
  simp only [List.getElem_drop, List.getElem_take, Nat.add_assoc]

/-! ## 2. Fused Double+Diagonal & Off-Diagonal Sub-Proofs -/

set_option linter.unusedVariables false in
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
    wp Γ Q X (mulSqrFusedExpr a na out) mSi := by
  unfold mulSqrFusedExpr
  have hnaGe1 : 1 ≤ na.toNat := Nat.le_trans (by decide) hnaGe2
  have h2naLt64 : 2 * na.toNat < 2 ^ 64 := Nat.two_mul na.toNat ▸ hsum64
  have h2naPos : 1 ≤ 2 * na.toNat := Nat.le_trans hnaGe1 (Nat.le_mul_of_pos_left _ (by decide))
  have h2naSub1Lt : 2 * na.toNat - 1 < outXs'.length :=
    hlen' ▸ two_mul_sub1_lt hnaGe1 hnout
  -- out[2 * na - 1] = 0
  have h2naSub1 : 2#64 * na - 1#64 = BitVec.ofNat 64 (2 * na.toNat - 1) := by
    have h2na : (2#64 * na).toNat = 2 * na.toNat := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt h2naLt64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (h2na ▸ h2naPos)),
      h2na, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2naLt64)]
  refine wp_step_mul_i64 (wp_step_sub_i64 (wp_ma_store_o (i := 2 * na.toNat - 1)
    (by dsimp only [Arg.val]; rw [bv64_2, bv64_1, h2naSub1, bv64_8, bv64_mul8_ofNat_eq])
    h2naSub1Lt hmSi fun mPreF hmPreF => ?_))
  let outOff := outXs'.set (2 * na.toNat - 1) 0#64
  have houtOffLen : outOff.length = outXs.length := (List.length_set ..).trans hlen'
  have houtOffVal : limbsVal (outOff.take (2 * na.toNat)) =
      sqrOffDiagSum aXs na.toNat na.toNat := by
    dsimp only [outOff]
    have htake := limbsVal_take_set_succ outXs' 0#64 h2naSub1Lt
    rw [Nat.sub_add_cancel h2naPos] at htake
    rw [htake, two_mul_sub1_eq na.toNat hnaGe1, hOffInv,
      ← sqrOffDiagSum_self_eq_pred aXs hnaGe1, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mul_zero, Nat.add_zero]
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
    (fun Jf hJf =>
      wp_step_jump (hJf (0#64, 0#64, false, ()) mPreF
        ⟨0, outOff, Nat.zero_le _, rfl, by decide, houtOffLen, rfl,
          by simp only [Nat.mul_zero, List.take_zero, limbsVal_nil, Bool.toNat_false,
            BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.zero_mul, Nat.mul_zero,
            sqrDiagSum],
          hmPreF⟩))
    ?_
  rintro Jf ⟨iBv, sh_c, cy, ⟨⟩⟩ mF ⟨iF, outXsF, hiFLe, hiFEq, hshLe, hlenF, hDropF,
    hFusedInv, hmF⟩ hRecF
  dsimp only at hiFEq; subst hiFEq
  have hiFToNat : (BitVec.ofNat 64 iF).toNat = iF :=
    bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt hiFLe na.isLt)
  by_cases hltF : iF < na.toNat
  · have hultFT : (BitVec.ofNat 64 iF).ult na = true := by
      rw [BitVec.ult, decide_eq_true_eq, hiFToNat]; exact hltF
    have h2iFLt : 2 * iF < outXsF.length := hlenF ▸ two_mul_lt_add hltF hnout
    have h2iF1Lt : 2 * iF + 1 < outXsF.length := hlenF ▸ two_mul_add1_lt hltF hnout
    refine wp_step_cmp_jnz_t hultFT ?_
    refine wp_ma_load_a (i := iF)
      (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq])
      (Nat.lt_of_lt_of_le hltF hna) hmF ?_
    refine wp_umulw_mk _ _ _ fun dlo dhi hdmul => ?_
    refine wp_mul2_load_o (i := 2 * iF)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_8, bv64_2si_mul8]) h2iFLt hmF ?_
    refine wp_mul2_add1_load_o (i := 2 * iF + 1)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_1, bv64_8, bv64_2si1_mul8]) h2iF1Lt hmF ?_
    refine wp_fused_shifts ?_
    refine wp_addc_mk _ _ _ _ fun s0 cy1 ha0 => ?_
    refine wp_addc_mk _ _ _ _ fun s1 cy2 ha1 => ?_
    refine wp_mul2_store_o (i := 2 * iF)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_8, bv64_2si_mul8]) h2iFLt hmF fun m1 hm1 => ?_
    refine wp_mul2_add1_store_o (i := 2 * iF + 1)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_1, bv64_8, bv64_2si1_mul8])
      (by rw [List.length_set]; exact h2iF1Lt) hm1 fun m2 hm2 => ?_
    refine wp_step_add_jump ?_
    dsimp only [Arg.val, vals]; rw [bv64_1, bv64_ofNat_add_eq iF 1]
    have ⟨hw0, hw1⟩ := drop_eq_getElem2 (k := 2 * iF) (hlenF.trans houtOffLen.symm) h2iF1Lt hDropF
    have hstep := sqr_fused_step_nat hshLe hdmul ha0 ha1
    have hshr63' : ∀ x : BitVec 64,
        x >>> ((BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64) = x >>> (63#64 : BitVec 64) :=
      fun _ => rfl
    rw [hshr63']
    refine hRecF (BitVec.ofNat 64 (iF + 1), outXsF[2 * iF + 1]'h2iF1Lt >>> 63#64,
        cy2, ()) m2 ?_
      ⟨iF + 1, (outXsF.set (2 * iF) s0).set (2 * iF + 1) s1, hltF, rfl, hstep.2,
        (List.length_set ..).trans ((List.length_set ..).trans hlenF), ?_, ?_, hm2⟩
    · show na.toNat - (BitVec.ofNat 64 (iF + 1)).toNat <
          na.toNat - (BitVec.ofNat 64 iF).toNat
      rw [hiFToNat, bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt hltF na.isLt)]
      exact sub_succ_lt_sub hltF
    · rw [Nat.mul_add 2 iF 1, set2_drop_succ2, ← List.drop_drop, hDropF, List.drop_drop]
    · rw [Nat.mul_add 2 iF 1,
        limbsVal_take_set_succ (outXsF.set (2 * iF) s0) s1 ((List.length_set ..).symm ▸ h2iF1Lt),
        limbsVal_take_set_succ outXsF s0 h2iFLt,
        limbsVal_take_succ (xs := outOff) (i := 2 * iF + 1) (houtOffLen ▸ hlenF ▸ h2iF1Lt),
        limbsVal_take_succ (xs := outOff) (i := 2 * iF) (houtOffLen ▸ hlenF ▸ h2iFLt),
        sqrDiagSum, getElem!_pos aXs iF (Nat.lt_of_lt_of_le hltF hna), ← hw0, ← hw1]
      exact sqr_fused_inv_step hFusedInv hstep.1
  · have hiFEqNa : iF = na.toNat := eq_of_le_not_lt hiFLe hltF
    subst hiFEqNa
    have hultFF : (BitVec.ofNat 64 na.toNat).ult na = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hiFToNat]; exact Nat.lt_irrefl _
    refine wp_step_cmp_jnz_f hultFF (wp_step_mul_i64 ?_)
    have h2naEq : 2#64 * na = BitVec.ofNat 64 (2 * na.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, BitVec.toNat_ofNat]
    dsimp only [Arg.val]; rw [bv64_2, h2naEq]
    have hFinalSq : limbsVal (outXsF.take (2 * na.toNat)) =
        limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) := by
      rw [houtOffVal, sqr_decomp_nat aXs na.toNat hna] at hFusedInv
      have hltSq : limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) <
          2 ^ (64 * (2 * na.toNat)) := by
        have haLt := limbsVal_lt_pow (aXs.take na.toNat)
        rw [List.length_take_of_le hna] at haLt
        have hmul := Nat.mul_lt_mul'' haLt haLt
        rwa [← Nat.pow_add, ← Nat.mul_add, ← Nat.two_mul] at hmul
      rw [Nat.add_comm] at hFusedInv
      exact drop_high_carry hFusedInv hltSq
    exact bn_trim_tail_wp hTrim (nMax := 2 * na.toNat) h2naLt64
      (hlenF ▸ Nat.two_mul na.toNat ▸ hnout) hmF hFinalSq
      fun hLenLe hTakeEq =>
        hQ outXsF mF hlenF (hlenF ▸ hLenLe) hTakeEq hmF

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
    wp Γ Q X (mulSqrOffDiagExpr a na out) mR0 := by
  unfold mulSqrOffDiagExpr
  have hnaGe1 : 1 ≤ na.toNat := Nat.le_trans (by decide) hnaGe2
  have hlen0Eq : (na - 1#64).toNat = na.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ na.toNat; exact hnaGe1))]; rfl
  -- Outer off-diagonal loop `while (si + 1 < na)` (si = 1 .. na - 1)
  refine wp_cursor_up_loop 1 (na.toNat - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt)
    (α := List (BitVec 64))
    (fun si outXs' mSi => outXs'.length = outXs.length ∧
      limbsVal (outXs'.take (si + na.toNat)) = sqrOffDiagSum aXs na.toNat si ∧
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mSi)
    (fun Jsi hJsi =>
      wp_step_jump (hJsi outXsR0 mR0 (Nat.le_sub_of_add_le hnaGe2) ⟨hlenR0, hRow0, hmR0⟩))
    ?_
  intro Jsi si outXs' mSi hsiLe hsiLt64 hsiToNat ⟨hlen', hOffInv, hmSi⟩ hRecSi
  refine wp_step_add_i64 ?_
  have hsi1Le : si + 1 ≤ na.toNat := Nat.add_le_of_le_sub hnaGe1 hsiLe
  have hsi1Lt64 : si + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hsi1Le na.isLt
  have hsi1ToNat : (BitVec.ofNat 64 si + 1#64).toNat = si + 1 := by
    rw [bv64_ofNat_add_eq, bv_toNat_ofNat_lt hsi1Lt64]
  by_cases hltSi : si + 1 < na.toNat
  · have hultSiT : (BitVec.ofNat 64 si + 1#64).ult na = true := by
      rw [BitVec.ult, decide_eq_true_eq, hsi1ToNat]; exact hltSi
    have hsiLtA : si < aXs.length := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hltSi) hna
    refine wp_step_cmp_jnz_t hultSiT ?_
    refine wp_ma_load_a (i := si)
      (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq]) hsiLtA hmSi ?_
    refine wp_step_add_i64 (wp_step_mul_add (wp_step_mul_i64 (wp_step_add_i64
      (wp_step_mul_add (wp_step_sub_i64 (wp_step_sub_i64 (wp_step_and_i64 ?_)))))))
    let ai := aXs[si]'hsiLtA
    let rLen := na.toNat - 1 - si
    let rLenBv := (na - 1#64) - BitVec.ofNat 64 si
    have hrLenEq : rLenBv.toNat = rLen := by
      dsimp only [rLenBv, rLen]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlen0Eq, hsiToNat]; exact hsiLe)),
        hlen0Eq, hsiToNat]
    let rLen4Bv := rLenBv &&& 0xfffffffffffffffc#64
    let rLen4 := rLen4Bv.toNat
    have hrLen4Eq : rLen4 = rLen - rLen % 4 := by
      dsimp only [rLen4, rLen4Bv]; rw [bv64_and_neg4_toNat, hrLenEq]
    have hrLen4Dvd : rLen4 % 4 = 0 := hrLen4Eq ▸ sub_mod4_dvd4 rLen
    have hrLen4Le : rLen4 ≤ rLen := hrLen4Eq ▸ Nat.sub_le rLen (rLen % 4)
    have hrLenLt64 : rLen < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) na.isLt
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
      (fun Jk4 hJk4 =>
        wp_step_jump (hJk4 (0#64, 0#64, ()) mSi
          ⟨0, outXs', Nat.zero_le _, rfl, rfl, hlen',
            by simp only [List.take_zero, limbsVal_nil, BitVec.toNat_ofNat, Nat.zero_mod,
              Nat.mul_zero, Nat.add_zero, hOffInv],
            hmSi⟩))
      ?_
    rintro Jk4 ⟨carry, kBv, ⟨⟩⟩ mIn ⟨kNat, outXs'', hkLe4, hkDvd4, hkEq4, hlen'', hInInv,
      hmIn⟩ hRecK4
    dsimp only at hkEq4; subst hkEq4
    have hkToNat4 : (BitVec.ofNat 64 kNat).toNat = kNat :=
      bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_trans hkLe4 hrLen4Le) hrLenLt64)
    by_cases hltK4 : kNat < rLen4
    · have hultK4T : (BitVec.ofNat 64 kNat).ult rLen4Bv = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat4]; exact hltK4
      refine wp_step_cmp_jnz_t hultK4T ?_
      have hk4Le4 : kNat + 4 ≤ rLen4 := add4_le_of_dvd4 hltK4 hkDvd4 hrLen4Dvd
      have hA4 : si + 1 + kNat + 4 ≤ aXs.length :=
        si_add4_le_a hsi1Le hna hrLen4Le hk4Le4
      have hO4 : 2 * si + 1 + kNat + 4 ≤ outXs.length :=
        two_si_add4_le_out hsi1Le hnout hrLen4Le hk4Le4
      have hO4'' : 2 * si + 1 + kNat + 4 ≤ outXs''.length := hlen'' ▸ hO4
      have hadd4 : BitVec.ofNat 64 kNat + 4#64 = BitVec.ofNat 64 (kNat + 4) :=
        bv64_ofNat_add_eq kNat 4
      -- Limb 0
      refine wp_ma_load_a (i := si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_si1 a si kNat) (lt_add4_0 hA4) hmIn ?_
      refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
      refine wp_addc_mk _ _ _ _ fun t0 ox0 ht0 => ?_
      refine wp_ma_load_o (i := 2 * si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_2si1 out si kNat) (lt_add4_0 hO4'') hmIn ?_
      refine wp_addc_mk _ _ _ _ fun o0 cx0 ho0 => ?_
      refine wp_ma_store_o (i := 2 * si + 1 + kNat)
        (by dsimp only [Arg.val]; exact bv64_off_2si1 out si kNat) (lt_add4_0 hO4'') hmIn
        fun m1 hm1 => ?_
      have hlenS1 : (outXs''.set (2 * si + 1 + kNat) o0).length = outXs.length :=
        (List.length_set ..).trans hlen''
      -- Limb 1
      refine wp_ama_addmul_limb (ia := si + 1 + kNat + 1) (io := 2 * si + 1 + kNat + 1)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 1)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 1)
        (lt_add4_1 hA4) (lt_add4_1_eq hlenS1 hO4) hm1
        fun l1 h1 t1 ox1 o1 cx1 hm1' ht1 ho1 m2 hm2 => ?_
      have hlenS2 : ((outXs''.set (2 * si + 1 + kNat) o0).set
          (2 * si + 1 + kNat + 1) o1).length = outXs.length :=
        (List.length_set ..).trans hlenS1
      -- Limb 2
      refine wp_ama_addmul_limb (ia := si + 1 + kNat + 2) (io := 2 * si + 1 + kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 2)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 2)
        (lt_add4_2 hA4) (lt_add4_2_eq hlenS2 hO4) hm2
        fun l2 h2 t2 ox2 o2 cx2 hm2' ht2 ho2 m3 hm3 => ?_
      have hlenS3 : (((outXs''.set (2 * si + 1 + kNat) o0).set
          (2 * si + 1 + kNat + 1) o1).set (2 * si + 1 + kNat + 2) o2).length = outXs.length :=
        (List.length_set ..).trans hlenS2
      -- Limb 3
      refine wp_ama_addmul_limb (ia := si + 1 + kNat + 3) (io := 2 * si + 1 + kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_off_si1_d a si kNat 3)
        (by dsimp only [Arg.val]; exact bv64_off_2si1_d out si kNat 3)
        (lt_add4_3 hA4) (lt_add4_3_eq hlenS3 hO4) hm3
        fun l3 h3 t3 ox3 o3 cx3 hm3' ht3 ho3 m4 hm4 => ?_
      -- Carry merge
      refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
      refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
      have hE1 : (outXs''.set (2 * si + 1 + kNat) o0)[2 * si + 1 + kNat + 1]'(
          lt_add4_1_eq hlenS1 hO4) = outXs''[2 * si + 1 + kNat + 1]'(lt_add4_1 hO4'') := by
        rw [List.getElem_set_ne (ne_succ0 _)]
      have hE2 : ((outXs''.set (2 * si + 1 + kNat) o0).set (2 * si + 1 + kNat + 1) o1)[
          2 * si + 1 + kNat + 2]'(lt_add4_2_eq hlenS2 hO4) =
          outXs''[2 * si + 1 + kNat + 2]'(lt_add4_2 hO4'') := by
        rw [List.getElem_set_ne (ne_succ2 _), List.getElem_set_ne (ne_succ1 _)]
      have hE3 : (((outXs''.set (2 * si + 1 + kNat) o0).set (2 * si + 1 + kNat + 1) o1).set
          (2 * si + 1 + kNat + 2) o2)[2 * si + 1 + kNat + 3]'(lt_add4_3_eq hlenS3 hO4) =
          outXs''[2 * si + 1 + kNat + 3]'(lt_add4_3 hO4'') := by
        rw [List.getElem_set_ne (ne_succ32 _), List.getElem_set_ne (ne_succ31 _),
          List.getElem_set_ne (ne_succ30 _)]
      dsimp only [Arg.val] at ho1 ho2 ho3
      rw [hE1] at ho1; rw [hE2] at ho2; rw [hE3] at ho3
      have hStep4 := addmul1_step4_nat hm0' hm1' hm2' hm3'
        ht0 ho0 ht1 ho1 ht2 ho2 ht3 ho3 hc1 hc2
      refine wp_step_add_jump ?_
      dsimp only [Arg.val, vals]; rw [bv64_4, hadd4]
      refine hRecK4 (c2, BitVec.ofNat 64 (kNat + 4), ()) m4 ?_
        ⟨kNat + 4, _, hk4Le4, add4_dvd4 hkDvd4,
          rfl, (List.length_set ..).trans hlenS3, ?_, hm4⟩
      · show rLen4 - (BitVec.ofNat 64 (kNat + 4)).toNat < rLen4 - (BitVec.ofNat 64 kNat).toNat
        rw [hkToNat4, bv_toNat_ofNat_lt (add4_lt64_of_le hk4Le4 hrLen4Le hsum64)]
        exact sub_add4_lt_sub hk4Le4
      · rw [limbsVal_drop_take_add4 (xs := aXs) (n := na.toNat) (off := si + 1) (k := kNat)
          (add4_drop_lt hsi1Le hrLen4Le hk4Le4) hna]
        exact sqr_addmul_step (step := 4)
          (limbsVal_set4_window outXs'' o0 o1 o2 o3 (i := 2 * si + 1 + kNat)
            (M := si + na.toNat) (add4_o_le_m hsi1Le hrLen4Le hk4Le4)
            (si_na_le_out hlen'' hltSi hnout))
          hStep4 hInInv
    · have hkEqR4 : kNat = rLen4 := eq_of_le_not_lt hkLe4 hltK4
      subst hkEqR4
      have hultK4F : (BitVec.ofNat 64 rLen4).ult rLen4Bv = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat4]; exact Nat.lt_irrefl _
      refine wp_step_cmp_jnz_f hultK4F ?_
      -- Inner 1x tail loop `while (k < rLen)`
      refine wp_pair_up_loop rLen4 rLen hrLenLt64 (α := List (BitVec 64))
        (fun k carryT outXsT mT => outXsT.length = outXs.length ∧
          limbsVal (outXsT.take (si + na.toNat)) +
              2 ^ (64 * (2 * si + 1 + k)) * carryT.toNat =
            sqrOffDiagSum aXs na.toNat si +
              2 ^ (64 * (2 * si + 1)) *
                (ai.toNat * limbsVal (((aXs.take na.toNat).drop (si + 1)).take k)) ∧
          (array64 out outXsT ⋆ (array64 a aXs ⋆ R)) mT)
        (fun Jkt hJkt =>
          wp_step_jump (hJkt carry outXs'' mIn hrLen4Le ⟨hlen'', hInInv, hmIn⟩))
        ?_
      intro Jkt k carryT outXsT mT hkLeT hkLt64T hkToNatT ⟨hlenT', hInInvT, hmT'⟩ hRecKt
      by_cases hltKt : k < rLen
      · have hultKtT : (BitVec.ofNat 64 k).ult rLenBv = true := by
          rw [BitVec.ult, decide_eq_true_eq, hkToNatT, hrLenEq]; exact hltKt
        refine wp_step_cmp_jnz_t hultKtT ?_
        refine wp_ma_load_a (i := si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_si1 a si k)
          (tail_add1_a hna hltKt) hmT' ?_
        refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
        refine wp_addc_mk _ _ _ _ fun t0 ox ht0 => ?_
        refine wp_ma_load_o (i := 2 * si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_2si1 out si k)
          (nat_lt_eq hlenT' (tail_add1_o hnout hltKt)) hmT' ?_
        refine wp_addc_mk _ _ _ _ fun o0 cx ho0 => ?_
        refine wp_ma_store_o (i := 2 * si + 1 + k)
          (by dsimp only [Arg.val]; exact bv64_off_2si1 out si k)
          (nat_lt_eq hlenT' (tail_add1_o hnout hltKt)) hmT'
          fun m1 hm1 => ?_
        refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
        refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
        refine wp_step_add_jump ?_
        refine hRecKt c2 (outXsT.set (2 * si + 1 + k) o0) m1 hltKt
          ⟨(List.length_set ..).trans hlenT', ?_, hm1⟩
        rw [limbsVal_drop_take_succ (xs := aXs) (n := na.toNat) (off := si + 1) (k := k)
          (tail_drop_lt hltKt) hna]
        exact sqr_addmul_step (step := 1)
          (limbsVal_take_set_of_lt outXsT o0 (p := 2 * si + 1 + k) (M := si + na.toNat)
            (tail_o_le_m rfl hltKt) (si_na_le_out hlenT' hltSi hnout))
          (addmul1_step1_nat hmul ht0 ho0 hc1 hc2)
          hInInvT
      · have hkEqR : k = rLen := eq_of_le_not_lt hkLeT hltKt
        subst hkEqR
        have hultKtF : (BitVec.ofNat 64 rLen).ult rLenBv = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hkToNatT, hrLenEq]; exact Nat.lt_irrefl _
        refine wp_step_cmp_jnz_f hultKtF ?_
        have hsinaEq : BitVec.ofNat 64 si + na = BitVec.ofNat 64 (si + na.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod,
            Nat.mod_mod, ← Nat.add_mod]
        have hsinaLtOut : si + na.toNat < outXsT.length :=
          hlenT' ▸ Nat.lt_of_lt_of_le
            (Nat.add_lt_add_right (Nat.lt_of_succ_lt hltSi) na.toNat) hnout
        refine wp_ama_store_o (i := si + na.toNat)
          (by dsimp only [Arg.val]; rw [hsinaEq, bv64_8, bv64_mul8_ofNat_eq]) hsinaLtOut hmT'
          fun mRow hmRow => ?_
        refine wp_step_add_jump ?_
        refine hRecSi (outXsT.set (si + na.toNat) carryT) mRow (Nat.le_sub_of_add_le hltSi)
          ⟨(List.length_set ..).trans hlenT', ?_, hmRow⟩
        have htkAll : ((aXs.take na.toNat).drop (si + 1)).take rLen =
            (aXs.take na.toNat).drop (si + 1) := by
          apply List.take_of_length_le
          rw [List.length_drop, List.length_take_of_le hna]
          dsimp only [rLen]
          rw [Nat.sub_sub, Nat.add_comm 1 si]
          exact Nat.le_refl _
        have hidxEq : 2 * si + 1 + rLen = si + na.toNat := by
          dsimp only [rLen]
          rw [Nat.sub_sub, Nat.add_comm 1 si, Nat.two_mul, Nat.add_assoc si si 1,
            Nat.add_assoc si (si + 1), Nat.add_sub_of_le hsi1Le]
        rw [hidxEq] at hInInvT
        rw [Nat.add_right_comm si 1 na.toNat,
          limbsVal_take_set_succ outXsT carryT hsinaLtOut,
          hInInvT, htkAll, sqrOffDiagSum, getElem!_pos aXs si hsiLtA]
  · have hsiEq : si = na.toNat - 1 :=
      eq_of_le_not_lt hsiLe (fun h => hltSi (Nat.add_lt_of_lt_sub h))
    subst hsiEq
    have hultSiF : (BitVec.ofNat 64 (na.toNat - 1) + 1#64).ult na = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hsi1ToNat, Nat.sub_add_cancel hnaGe1]
      exact Nat.lt_irrefl _
    refine wp_step_cmp_jnz_f hultSiF ?_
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
    wp Γ Q X (mulSqrExpr a na out) m := by
  unfold mulSqrExpr
  have ha0Lt : 0 < aXs.length := Nat.lt_of_lt_of_le hnaPos hna
  have ho0Lt : 0 < outXs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnaPos (Nat.le_add_right _ _)) hnout
  by_cases hna1 : na.toNat = 1
  · have hnaEq1 : na = 1#64 := BitVec.eq_of_toNat_eq hna1
    have hcond : (na == 1#64) = true := by rw [hnaEq1]; rfl
    have ho2Le : 2 ≤ outXs.length := by rw [hna1] at hnout; exact hnout
    have ho1Lt : 1 < outXs.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) ho2Le
    refine wp_step_cmp_jnz_t hcond ?_
    refine wp_ma_load_a (i := 0) rfl ha0Lt hm ?_
    refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
    refine wp_ma_store_o (i := 0) rfl ho0Lt hm fun m1 hm1 => ?_
    refine wp_ma_store_o (i := 1) rfl ((List.length_set ..).symm ▸ ho1Lt) hm1 fun m2 hm2 => ?_
    have ha1 : aXs.take na.toNat = [aXs[0]'ha0Lt] := by
      rw [hna1, show 1 = 0 + 1 from rfl, List.take_succ_eq_append_getElem ha0Lt]; rfl
    have htake2 : limbsVal (((outXs.set 0 lo).set 1 hi).take 2) =
        limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) := by
      rw [show 2 = 1 + 1 from rfl,
        limbsVal_take_set_succ (outXs.set 0 lo) hi ((List.length_set ..).symm ▸ ho1Lt),
        limbsVal_take_set_succ outXs lo ho0Lt, limbsVal_take_zero, Nat.zero_add,
        Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one, ha1,
        limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
      dsimp only [Arg.val] at hmul
      rw [Nat.add_comm, Nat.mul_comm]
      exact hmul
    exact bn_trim_tail_wp hTrim (nMax := 2) (by decide)
      (by rw [List.length_set, List.length_set]; exact ho2Le) hm2 htake2
      fun hLenLe hTakeEq => hQ _ m2 ((List.length_set ..).trans (List.length_set ..))
        (by rw [List.length_set, List.length_set] at hLenLe; exact hLenLe) hTakeEq hm2
  · have hnaGe2 : 2 ≤ na.toNat :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hnaPos (Ne.symm hna1))
    have hnaNe1 : (na == 1#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hna1 (congrArg BitVec.toNat h)
    refine wp_step_cmp_jnz_f hnaNe1 ?_
    -- out[0] = 0; Row 0: mul_1 of a[1..na-1] by a[0] into out[1..na-1], out[na] = carry0
    refine wp_ma_store_o (i := 0) rfl ho0Lt hm fun m0 hm0 => ?_
    refine wp_ma_load_a (i := 0) rfl ha0Lt hm0 ?_
    refine wp_step_add_i64 (wp_step_add_i64 (wp_step_sub_i64 (wp_step_and_i64 ?_)))
    let av0 := aXs[0]'ha0Lt
    let out0 := outXs.set 0 0#64
    have hout0Len : out0.length = outXs.length := List.length_set
    have hlen0Eq : (na - 1#64).toNat = na.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ na.toNat; exact hnaPos))]; rfl
    let len0Bv := na - 1#64
    let len0 := na.toNat - 1
    let len0_4Bv := len0Bv &&& 0xfffffffffffffffc#64
    let len0_4 := len0_4Bv.toNat
    have hlen0_4Eq : len0_4 = len0 - len0 % 4 := by
      dsimp only [len0_4, len0_4Bv, len0Bv, len0]; rw [bv64_and_neg4_toNat, hlen0Eq]
    have hlen0_4Dvd : len0_4 % 4 = 0 := hlen0_4Eq ▸ sub_mod4_dvd4 len0
    have hlen0_4Le : len0_4 ≤ len0 := hlen0_4Eq ▸ Nat.sub_le len0 (len0 % 4)
    have hlen0Lt64 : len0 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt
    -- Row 0, 4x loop `while (k0 < len0_4)`
    refine wp_loop_inv
      (fun (ys : Tup Val [i64, i64]) mL =>
        ∃ kNat outXs0, kNat ≤ len0_4 ∧ kNat % 4 = 0 ∧ ys.2.1 = BitVec.ofNat 64 kNat ∧
          outXs0.length = outXs.length ∧
          limbsVal (outXs0.take (kNat + 1)) + 2 ^ (64 * (kNat + 1)) * ys.1.toNat =
            2 ^ 64 * (av0.toNat * limbsVal (((aXs.take na.toNat).drop 1).take kNat)) ∧
          (array64 out outXs0 ⋆ (array64 a aXs ⋆ R)) mL)
      (fun (ys : Tup Val [i64, i64]) _ => len0_4 - ys.2.1.toNat)
      (fun J0 hJ0 =>
        wp_step_jump (hJ0 (0#64, 0#64, ()) m0
          ⟨0, out0, Nat.zero_le _, rfl, rfl, hout0Len,
            by
              have h0 := limbsVal_take_set_succ outXs 0#64 ho0Lt
              simp only [out0, Nat.zero_add, h0, List.take_zero, limbsVal_nil,
                BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero],
            hm0⟩))
      ?_
    rintro J0 ⟨carry0, k0Bv, ⟨⟩⟩ mL ⟨kNat, outXs0, hkLe, hkDvd, hkEq, hlen0', hInv0, hmL⟩ hRec0
    dsimp only at hkEq; subst hkEq
    have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat :=
      bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_trans hkLe hlen0_4Le) hlen0Lt64)
    by_cases hlt0 : kNat < len0_4
    · have hult0T : (BitVec.ofNat 64 kNat).ult len0_4Bv = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact hlt0
      refine wp_step_cmp_jnz_t hult0T ?_
      have hk4Le : kNat + 4 ≤ len0_4 := add4_le_of_dvd4 hlt0 hkDvd hlen0_4Dvd
      have hA0_4 : kNat + 1 + 4 ≤ aXs.length := row0_add4_le hnaPos hna hlen0_4Le hk4Le
      have hO0_4 : kNat + 1 + 4 ≤ outXs.length :=
        row0_add4_le hnaPos (Nat.le_trans (Nat.le_add_right _ _) hnout) hlen0_4Le hk4Le
      have hO0_4' : kNat + 1 + 4 ≤ outXs0.length := hlen0' ▸ hO0_4
      have hadd4 : BitVec.ofNat 64 kNat + 4#64 = BitVec.ofNat 64 (kNat + 4) :=
        bv64_ofNat_add_eq kNat 4
      -- Limb 0
      refine wp_ma_load_a (i := kNat + 1)
        (by dsimp only [Arg.val]; rw [bv64_8, bv64_plus8_add]) (lt_add4_0 hA0_4) hmL ?_
      refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
      refine wp_addc_mk _ _ _ _ fun s0 c0 ha0 => ?_
      refine wp_ma_store_o (i := kNat + 1)
        (by dsimp only [Arg.val]; rw [bv64_8, bv64_plus8_add]) (lt_add4_0 hO0_4') hmL
        fun m1 hm1 => ?_
      have hlenR1 : (outXs0.set (kNat + 1) s0).length = outXs.length :=
        (List.length_set ..).trans hlen0'
      -- Limb 1
      refine wp_ama_mul1_limb (ia := kNat + 2) (io := kNat + 2)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 1)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 1)
        (lt_add4_1 hA0_4) (lt_add4_1_eq hlenR1 hO0_4) hm1 fun l1 h1 s1 c1 hm1' ha1 m2 hm2 => ?_
      have hlenR2 : ((outXs0.set (kNat + 1) s0).set (kNat + 2) s1).length = outXs.length :=
        (List.length_set ..).trans hlenR1
      -- Limb 2
      refine wp_ama_mul1_limb (ia := kNat + 3) (io := kNat + 3)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 2)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 2)
        (lt_add4_2 hA0_4) (lt_add4_2_eq hlenR2 hO0_4) hm2 fun l2 h2 s2 c2 hm2' ha2 m3 hm3 => ?_
      have hlenR3 : (((outXs0.set (kNat + 1) s0).set (kNat + 2) s1).set
          (kNat + 3) s2).length = outXs.length := (List.length_set ..).trans hlenR2
      -- Limb 3
      refine wp_ama_mul1_limb (ia := kNat + 4) (io := kNat + 4)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d a kNat 3)
        (by dsimp only [Arg.val]; exact bv64_plus8_add_d out kNat 3)
        (lt_add4_3 hA0_4) (lt_add4_3_eq hlenR3 hO0_4) hm3 fun l3 h3 s3 c3 hm3' ha3 m4 hm4 => ?_
      refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
      refine wp_step_add_jump ?_
      dsimp only [Arg.val, vals]; rw [bv64_4, hadd4]
      refine hRec0 (cy, BitVec.ofNat 64 (kNat + 4), ()) m4 ?_
        ⟨kNat + 4, _, hk4Le, add4_dvd4 hkDvd,
          rfl, (List.length_set ..).trans hlenR3, ?_, hm4⟩
      · show len0_4 - (BitVec.ofNat 64 (kNat + 4)).toNat < len0_4 - (BitVec.ofNat 64 kNat).toNat
        rw [hkToNat, bv_toNat_ofNat_lt (row0_add4_lt64 hk4Le hlen0_4Le hsum64)]
        exact sub_add4_lt_sub hk4Le
      · dsimp only [Arg.val]
        have hset4 := limbsVal_set4_take outXs0 s0 s1 s2 s3 (i := kNat + 1) hO0_4'
        have ha4 := limbsVal_drop_take_add4 (xs := aXs) (n := na.toNat) (off := 1) (k := kNat)
          (row0_add4_drop hnaPos hlen0_4Le hk4Le) hna
        rw [Nat.add_right_comm kNat 4 1, Nat.add_assoc kNat 1 1,
          Nat.add_assoc kNat 1 2, Nat.add_assoc kNat 1 3] at hset4 ⊢
        rw [hset4, ha4]
        have hstep := mul1_step4_nat hm0' hm1' hm2' hm3' ha0 ha1 ha2 ha3 hcy
        simp only [Nat.add_comm 1 kNat]
        exact sqr_row0_step (step := 4) hInv0 hstep
    · have hkEq4 : kNat = len0_4 := eq_of_le_not_lt hkLe hlt0
      subst hkEq4
      have hult0F : (BitVec.ofNat 64 len0_4).ult len0_4Bv = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; exact Nat.lt_irrefl _
      refine wp_step_cmp_jnz_f hult0F ?_
      -- Row 0, 1x tail loop `while (k0 < len0)`
      refine wp_pair_up_loop len0_4 len0 hlen0Lt64 (α := List (BitVec 64))
        (fun k carryT outXsT mT => outXsT.length = outXs.length ∧
          limbsVal (outXsT.take (k + 1)) + 2 ^ (64 * (k + 1)) * carryT.toNat =
            2 ^ 64 * (av0.toNat * limbsVal (((aXs.take na.toNat).drop 1).take k)) ∧
          (array64 out outXsT ⋆ (array64 a aXs ⋆ R)) mT)
        (fun J0t hJ0t =>
          wp_step_jump (hJ0t carry0 outXs0 mL hlen0_4Le ⟨hlen0', hInv0, hmL⟩))
        ?_
      intro J0t k carryT outXsT mT hkLeT hkLt64T hkToNatT ⟨hlenT, hInvT, hmT⟩ hRec0t
      by_cases hltT : k < len0
      · have hultTT : (BitVec.ofNat 64 k).ult len0Bv = true := by
          rw [BitVec.ult, decide_eq_true_eq, hkToNatT, hlen0Eq]; exact hltT
        refine wp_step_cmp_jnz_t hultTT ?_
        refine wp_ma_load_a (i := k + 1)
          (by dsimp only [Arg.val]; rw [bv64_8, bv64_plus8_add])
          (row0_tail_lt hna hltT) hmT ?_
        refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
        refine wp_addc_mk _ _ _ _ fun s c hadd => ?_
        refine wp_ma_store_o (i := k + 1)
          (by dsimp only [Arg.val]; rw [bv64_8, bv64_plus8_add])
          (nat_lt_eq hlenT (row0_tail_lt (Nat.le_trans (Nat.le_add_right _ _) hnout) hltT))
          hmT fun m1 hm1 => ?_
        refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
        refine wp_step_add_jump ?_
        refine hRec0t cy (outXsT.set (k + 1) s) m1 hltT
          ⟨(List.length_set ..).trans hlenT, ?_, hm1⟩
        have hset1 := limbsVal_take_set_succ outXsT s (i := k + 1)
          (nat_lt_eq hlenT (row0_tail_lt (Nat.le_trans (Nat.le_add_right _ _) hnout) hltT))
        have ha1 := limbsVal_drop_take_succ (xs := aXs) (n := na.toNat) (off := 1) (k := k)
          (row0_tail_drop hltT) hna
        rw [Nat.add_assoc k 1 1] at hset1 ⊢
        rw [hset1, ha1]
        simp only [Nat.add_comm 1 k]
        exact sqr_row0_step (step := 1) hInvT (mul1_step1_nat hmul hadd hcy)
      · have hkEqLen0 : k = len0 := eq_of_le_not_lt hkLeT hltT
        subst hkEqLen0
        have hultTF : (BitVec.ofNat 64 len0).ult len0Bv = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hkToNatT, hlen0Eq]; exact Nat.lt_irrefl _
        refine wp_step_cmp_jnz_f hultTF ?_
        have hnaLtOut : na.toNat < outXsT.length :=
          hlenT ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hnaPos) hnout
        refine wp_ma_store_o (i := na.toNat)
          (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_eq_r]) hnaLtOut hmT fun mR0 hmR0 => ?_
        have hRow0 : limbsVal ((outXsT.set na.toNat carryT).take (1 + na.toNat)) =
            sqrOffDiagSum aXs na.toNat 1 := by
          have htkAll : ((aXs.take na.toNat).drop 1).take len0 = (aXs.take na.toNat).drop 1 := by
            apply List.take_of_length_le
            rw [List.length_drop, List.length_take_of_le hna]
            exact Nat.le_refl _
          have hnaLen : na.toNat = len0 + 1 := (Nat.sub_add_cancel hnaPos).symm
          have htake := limbsVal_take_set_succ outXsT carryT hnaLtOut
          rw [Nat.add_comm 1 na.toNat, htake]
          rw [← hnaLen] at hInvT
          rw [hInvT, htkAll]
          simp only [sqrOffDiagSum, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
            getElem!_pos aXs 0 ha0Lt, av0]
        exact mulSqrOffDiag_wp hTrim (b := b) (nb := nb)
          hnaGe2 hna hnout hsum64 ((List.length_set ..).trans hlenT) hRow0 hmR0 hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
