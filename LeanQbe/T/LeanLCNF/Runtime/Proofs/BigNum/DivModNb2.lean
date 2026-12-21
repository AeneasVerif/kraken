/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Multi-Limb (`nb ≥ 2`) Möller-Granlund Division WP Proofs (`DivModNb2`)

Modular sub-expression WP proofs for the `nb ≥ 2` path of `bn_divmod`:
- `divmodNb2Tail_wp`: un-normalization (`s == 0` / `s > 0`), quotient shift-down, zero upper limbs
- `divmodNb2Submul_wp`: 4× split-chain `submul_1` + 1× tail + conditional pointer-walk add-back
- `divmodNb2JLoop_wp`: outer `j` down-loop (`u1 >= d1` / `div21` + 2-step `d0` check + `submul_1`)
- `divmodNb2_wp`: normalization (`s == 0` / `s > 0`) + `d0` load + handoff to `divmodNb2JLoop_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Head-Only WP Combinators, 4-Slice Separation & Shared Limb Loops -/

private theorem wp_step_copy_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.copy i64) (a, ())) k) m := by
  rw [wp_let_copy_eq]; exact hk

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; exact hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; exact hk

private theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; exact hk

private theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; exact hk

private theorem wp_step_cmp_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.evalBits a.val b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) k) m := by
  rw [wp_let_cmp_eq]; exact hk

private theorem wp_step_umulw_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (a.val * b.val, BitVec.ofNat 64 (a.val.toNat * b.val.toNat / 2 ^ 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.umulw 64) (a, b, ())) k) m := by
  rw [wp_let_umulw_eq]; exact hk

private theorem wp_step_addc_p2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {c : Arg Val .bool} {k : Tup Val [i64, .bool] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (a.val + b.val + BitVec.ofNat 64 c.val.toNat, p2AddcCarry 64 a.val b.val c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.addc 64) (a, b, c, ())) k) m := by
  rw [wp_let_addc_p2]; exact hk

private theorem wp_step_subb_p2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {c : Arg Val .bool} {k : Tup Val [i64, .bool] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (a.val - b.val - BitVec.ofNat 64 c.val.toNat, p2SubbBorrow 64 a.val b.val c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.subb 64) (a, b, c, ())) k) m := by
  rw [wp_let_subb_p2]; exact hk

private theorem wp_step_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {j : Cont ts} {args : Tup (Arg Val) ts} (h : j (vals args) m) :
    wp Γ Q X (.jump j args) m := by
  rw [wp_jump]; exact h

private theorem wp_step_cmp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = true) (ht : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp_i64 (wp_jnz_t hc ht)

private theorem wp_step_cmp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = false) (hf : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp_i64 (wp_jnz_f hc hf)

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

private theorem wp_step_add_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {j : Cont ts} {args : Tup Val [i64] → Tup (Arg Val) ts}
    (h : j (vals (args (a.val + b.val, ()))) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p => .jump j (args p)) m :=
  wp_step_add_i64 (wp_step_jump h)

private theorem sep4_norm (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (A ⋆ (B ⋆ (Q ⋆ (S ⋆ R)))) := by
  rw [sep_assoc (A ⋆ B ⋆ Q) S R, sep_assoc (A ⋆ B) Q (S ⋆ R), sep_assoc A B (Q ⋆ (S ⋆ R))]

private theorem sep4_pull_q (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (Q ⋆ (A ⋆ (B ⋆ (S ⋆ R)))) := by
  rw [sep4_norm, sep_comm_l B Q, sep_comm_l A Q]

private theorem sep4_pull_r (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (S ⋆ (A ⋆ (B ⋆ (Q ⋆ R)))) := by
  rw [sep4_norm, sep_comm_l Q S, sep_comm_l B S, sep_comm_l A S]

private theorem sep4_pull_aq (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (A ⋆ (Q ⋆ (B ⋆ (S ⋆ R)))) := by
  rw [sep4_norm, sep_comm_l B Q]

private theorem sep4_pull_br (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (B ⋆ (S ⋆ (A ⋆ (Q ⋆ R)))) := by
  rw [sep4_norm, sep_comm_l Q S, sep_comm_l A B, sep_comm_l A S]

private theorem sep4_pull_qr (A B Q S R : Mem 64 → Prop) :
    (A ⋆ B ⋆ Q ⋆ S ⋆ R) = (Q ⋆ (S ⋆ (A ⋆ (B ⋆ R)))) := by
  rw [sep4_norm, sep_comm_l B Q, sep_comm_l A Q, sep_comm_l B S, sep_comm_l A S]

private theorem wp_ld_q4 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : addr.val = q + BitVec.ofNat 64 (8 * i)) (hi : i < qXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k (qXs[i]'hi)) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 haddr hi (sep4_pull_q .. ▸ hm) hk

private theorem wp_st_q4 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont []}
    (haddr : addr.val = q + BitVec.ofNat 64 (8 * i)) (hi : i < qXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : ∀ m', (array64 a aXs ⋆ array64 b bXs ⋆ array64 q (qXs.set i v.val) ⋆
        array64 r rXs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 haddr hi (sep4_pull_q .. ▸ hm) fun m' hm' =>
    hk m' ((sep4_pull_q ..).symm ▸ hm')

private theorem wp_ld_r4 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a b q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : addr.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : wp Γ Q X (k (rXs[i]'hi)) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 haddr hi (sep4_pull_r .. ▸ hm) hk

private theorem wp_ld_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : addr.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (qWin[i]'hi)) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 haddr hi hm hk

private theorem wp_st_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont []}
    (haddr : addr.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : ∀ m', (array64 qj (qWin.set i v.val) ⋆ (array64 r rWin ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 haddr hi hm hk

private theorem wp_ld_rw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : addr.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (rWin[i]'hi)) m) :
    wp Γ Q X (.load i64 addr k) m :=
  wp_load_array64 haddr hi (sep_comm_l (array64 qj qWin) (array64 r rWin) R ▸ hm) hk

private theorem wp_ma_ld_rw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : base.val + idx.val * c8.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (rWin[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c8, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .load i64 (.var q.1) k) m :=
  wp_step_mul_add (wp_ld_rw haddr hi hm hk)

private theorem wp_ama_ld_rw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : base.val + (x.val + y.val) * c8.val = r + BitVec.ofNat 64 (8 * i))
    (hi : i < rWin.length) (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (rWin[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c8, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .load i64 (.var r.1) k) m :=
  wp_step_add_mul_add (wp_ld_rw haddr hi hm hk)

private theorem wp_ma_ld_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : base.val + idx.val * c8.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (qWin[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c8, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .load i64 (.var q.1) k) m :=
  wp_step_mul_add (wp_ld_qw haddr hi hm hk)

private theorem wp_ama_ld_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c8 base : Arg Val i64} {k : Val i64 → Expr Val Cont []}
    (haddr : base.val + (x.val + y.val) * c8.val = qj + BitVec.ofNat 64 (8 * i))
    (hi : i < qWin.length) (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X (k (qWin[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c8, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .load i64 (.var r.1) k) m :=
  wp_step_add_mul_add (wp_ld_qw haddr hi hm hk)

private theorem wp_ma_st_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v idx c8 base : Arg Val i64} {k : Expr Val Cont []}
    (haddr : base.val + idx.val * c8.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : ∀ m', (array64 qj (qWin.set i v.val) ⋆ (array64 r rWin ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, c8, ())) fun p =>
      .let_ (Op.mk (.add i64) (base, .var p.1, ())) fun q =>
      .store v (.var q.1) k) m :=
  wp_step_mul_add (wp_st_qw haddr hi hm hk)

private theorem wp_ama_st_qw {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v x y c8 base : Arg Val i64} {k : Expr Val Cont []}
    (haddr : base.val + (x.val + y.val) * c8.val = qj + BitVec.ofNat 64 (8 * i))
    (hi : i < qWin.length) (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : ∀ m', (array64 qj (qWin.set i v.val) ⋆ (array64 r rWin ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (x, y, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c8, ())) fun q =>
      .let_ (Op.mk (.add i64) (base, .var q.1, ())) fun r =>
      .store v (.var r.1) k) m :=
  wp_step_add_mul_add (wp_st_qw haddr hi hm hk)

/-- Shared 2-slice `while (i < n) { dst[i] = src[i]; i++; }` WP lemma. -/
private theorem divmod_copy_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {src dst n : BitVec 64} {srcXs dstXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kExit : Expr Val Cont []}
    (hm : (array64 src srcXs ⋆ (array64 dst dstXs ⋆ R)) m)
    (hsrc : n.toNat ≤ srcXs.length) (hdst : n.toNat ≤ dstXs.length)
    (hk : ∀ dstCur m', dstCur.length = dstXs.length →
      limbsVal (dstCur.take n.toNat) = limbsVal (srcXs.take n.toNat) →
      (array64 src srcXs ⋆ (array64 dst dstCur ⋆ R)) m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                  (Arg.var p.fst, Arg.var n, ())) fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_ (Op.mk (OpCode.mul i64)
                      (Arg.var p.fst, Arg.imm 8#64, ())) fun p_2 =>
                    Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var dst, Arg.var p_2.fst, ())) fun p_3 =>
                      Expr.let_ (Op.mk (OpCode.mul i64)
                          (Arg.var p.fst, Arg.imm 8#64, ())) fun p_4 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var src, Arg.var p_4.fst, ())) fun p_5 =>
                          Expr.load i64 (Arg.var p_5.fst) fun ld =>
                            Expr.store (Arg.var ld) (Arg.var p_3.fst)
                              (Expr.let_ (Op.mk (OpCode.add i64)
                                  (Arg.var p.fst, Arg.imm 1#64, ())) fun p' =>
                                Expr.jump Js.fst (Arg.var p'.fst, ())))
                  kExit)
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ()))) m := by
  refine wp_cursor_up_loop 0 n.toNat n.isLt (α := List (BitVec 64))
    (fun iNat dstCur mI =>
      dstCur.length = dstXs.length ∧
      limbsVal (dstCur.take iNat) = limbsVal (srcXs.take iNat) ∧
      (array64 src srcXs ⋆ (array64 dst dstCur ⋆ R)) mI)
    (fun J hJ => wp_step_jump (hJ dstXs m (Nat.zero_le _) ⟨rfl, rfl, hm⟩))
    ?_
  intro J iNat dstCur mI hiLe _ hiToNat ⟨hdL, hdVal, hmI⟩ hRec
  dsimp only [Blocks.get_here]
  by_cases hiLt : iNat < n.toNat
  · refine wp_step_cmp_jnz_t (dm_ult_true_bv hiLt) ?_
    refine wp_step_mul_add (wp_step_mul_add ?_)
    have hiS : iNat < srcXs.length := Nat.lt_of_lt_of_le hiLt hsrc
    have hiD : iNat < dstCur.length := hdL.symm ▸ Nat.lt_of_lt_of_le hiLt hdst
    refine wp_load_array64 (i := iNat)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hiS hmI ?_
    refine wp_store_array64 (base := dst) (xs := dstCur) (i := iNat)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hiD
      (sep_comm_l (array64 src srcXs) (array64 dst dstCur) R ▸ hmI)
      fun mPost hmPost => ?_
    refine wp_step_add_jump ?_
    dsimp only [Arg.val, vals] at hmPost ⊢
    refine hRec (dstCur.set iNat (srcXs[iNat]'hiS)) mPost hiLt
      ⟨(List.length_set ..).trans hdL, ?_,
        sep_comm_l (array64 dst _) (array64 src srcXs) R ▸ hmPost⟩
    rw [limbsVal_take_succ_set hiD, LimbGrind.limbsVal_take_succ hiS, hdVal]
  · refine wp_step_cmp_jnz_f (dm_ult_false_bv hiLt (Nat.lt_of_le_of_lt hiLe n.isLt)) ?_
    have hiEq : iNat = n.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hiLt)
    subst hiEq; exact hk dstCur mI hdL hdVal hmI

/-- Shared 2-slice `while (i < n) { v = src[i]; dst[i] = (v << s) | cy; cy = v >> (64-s); i++; }`
WP lemma. -/
private theorem divmod_shl_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {src dst n s : BitVec 64} {srcXs dstXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont []}
    (hm : (array64 src srcXs ⋆ (array64 dst dstXs ⋆ R)) m)
    (hsPos : 0 < s.toNat) (hsLt64 : s.toNat < 64)
    (hsrc : n.toNat ≤ srcXs.length) (hdst : n.toNat ≤ dstXs.length)
    (hk : ∀ (pOut : Tup Val [i64, i64]) dstCur m',
      dstCur.length = dstXs.length → pOut.fst.toNat < 2 ^ s.toNat →
      limbsVal (dstCur.take n.toNat) + 2 ^ (64 * n.toNat) * pOut.fst.toNat =
        limbsVal (srcXs.take n.toNat) * 2 ^ s.toNat →
      (array64 src srcXs ⋆ (array64 dst dstCur ⋆ R)) m' → wp Γ Q X (kExit pOut) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64, i64]) =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                  (Arg.var p.snd.fst, Arg.var n, ())) fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_ (Op.mk (OpCode.mul i64)
                      (Arg.var p.snd.fst, Arg.imm 8#64, ())) fun p_2 =>
                    Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var src, Arg.var p_2.fst, ())) fun p_3 =>
                      Expr.load i64 (Arg.var p_3.fst) fun ld =>
                        Expr.let_ (Op.mk (OpCode.mul i64)
                            (Arg.var p.snd.fst, Arg.imm 8#64, ())) fun p_4 =>
                          Expr.let_ (Op.mk (OpCode.add i64)
                              (Arg.var dst, Arg.var p_4.fst, ())) fun p_5 =>
                            Expr.let_ (Op.mk (OpCode.shl i64)
                                (Arg.var ld, Arg.var s, ())) fun p_6 =>
                              Expr.let_ (Op.mk (OpCode.or i64)
                                  (Arg.var p_6.fst, Arg.var p.fst, ())) fun p_7 =>
                                Expr.store (Arg.var p_7.fst) (Arg.var p_5.fst)
                                  (Expr.let_ (Op.mk (OpCode.lshr i64)
                                      (Arg.var ld, Arg.var (64#64 - s), ())) fun p_8 =>
                                    Expr.let_ (Op.mk (OpCode.add i64)
                                        (Arg.var p.snd.fst, Arg.imm 1#64, ())) fun p' =>
                                      Expr.jump Js.fst (Arg.var p_8.fst, Arg.var p'.fst, ())))
                  (kExit p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0#64, Arg.imm 0#64, ()))) m := by
  have h64s : (64#64 - s).toNat = 64 - s.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change s.toNat ≤ 64; exact Nat.le_of_lt hsLt64))
  have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
  have h64sMod : (64#64 - s).toNat % 64 = 64 - s.toNat := by
    rw [h64s, Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 64) hsPos)]
  have hsBvEq : BitVec.ofNat 64 s.toNat = s := bv64_ofNat_toNat s
  refine wp_pair_up_loop 0 n.toNat n.isLt (t0 := i64) (α := List (BitVec 64))
    (fun iNat cy dstCur mI =>
      dstCur.length = dstXs.length ∧ cy.toNat < 2 ^ s.toNat ∧
      limbsVal (dstCur.take iNat) + 2 ^ (64 * iNat) * cy.toNat =
        limbsVal (srcXs.take iNat) * 2 ^ s.toNat ∧
      (array64 src srcXs ⋆ (array64 dst dstCur ⋆ R)) mI)
    (fun J hJ => wp_step_jump (hJ 0#64 dstXs m (Nat.zero_le _)
      ⟨rfl, Nat.two_pow_pos _, by simp only [List.take_zero, limbsVal_nil, Nat.mul_zero,
        BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.zero_mul], hm⟩))
    ?_
  intro J iNat cy dstCur mI hiLe _ hiToNat ⟨hdL, hcyLt, hdVal, hmI⟩ hRec
  dsimp only [Blocks.get_here]
  by_cases hiLt : iNat < n.toNat
  · refine wp_step_cmp_jnz_t (dm_ult_true_bv hiLt) ?_
    have hiS : iNat < srcXs.length := Nat.lt_of_lt_of_le hiLt hsrc
    have hiD : iNat < dstCur.length := hdL.symm ▸ Nat.lt_of_lt_of_le hiLt hdst
    refine wp_step_mul_add (wp_load_array64 (i := iNat)
      (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hiS hmI ?_)
    refine wp_step_mul_add (wp_step_shl_i64 (wp_step_or_i64
      (wp_store_array64 (base := dst) (xs := dstCur) (i := iNat)
        (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hiD
        (sep_comm_l (array64 src srcXs) (array64 dst dstCur) R ▸ hmI)
        fun mPost hmPost => ?_)))
    refine wp_step_lshr_i64 (wp_step_add_jump ?_)
    have ⟨hCyNextLt, hStepEq⟩ := limbsVal_shl_step hsLt64 hcyLt hdVal (v := srcXs[iNat]'hiS)
    rw [hsBvEq, h64s] at hCyNextLt hStepEq
    dsimp only [Arg.val, vals] at hmPost ⊢
    rw [h64sMod]
    rw [hsMod] at hmPost
    refine hRec _ (dstCur.set iNat _) mPost hiLt
      ⟨(List.length_set ..).trans hdL, hCyNextLt, ?_,
        sep_comm_l (array64 dst _) (array64 src srcXs) R ▸ hmPost⟩
    rw [limbsVal_take_succ_set hiD, LimbGrind.limbsVal_take_succ hiS]
    exact hStepEq
  · refine wp_step_cmp_jnz_f (dm_ult_false_bv hiLt (Nat.lt_of_le_of_lt hiLe n.isLt)) ?_
    have hiEq : iNat = n.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hiLt)
    subst hiEq
    exact hk (cy, BitVec.ofNat 64 n.toNat, ()) dstCur mI hdL hcyLt hdVal hmI

private theorem set4_take (xs : List (BitVec 64)) (i : Nat) (o0 o1 o2 o3 : BitVec 64)
    (h : i + 4 ≤ xs.length) :
    let xs' := (((xs.set i o0).set (i + 1) o1).set (i + 2) o2).set (i + 3) o3
    limbsVal (xs'.take (i + 4)) =
      limbsVal (xs.take i) + 2 ^ (64 * i) * limbsVal [o0, o1, o2, o3] ∧
    xs'.drop (i + 4) = xs.drop (i + 4) := by
  refine ⟨limbsVal_set4_take xs o0 o1 o2 o3 h, ?_⟩
  rw [List.drop_set_of_lt (Nat.add_lt_add_left (by decide : 3 < 4) i),
    List.drop_set_of_lt (Nat.add_lt_add_left (by decide : 2 < 4) i),
    List.drop_set_of_lt (Nat.add_lt_add_left (by decide : 1 < 4) i),
    List.drop_set_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 4))]

/-! ## 2. Arithmetic & Bound Helpers -/

private theorem dm_lt_of_eq {x n l : Nat} (h : l = n) (hx : x < n) : x < l := h.symm ▸ hx
private theorem dm_le_of_eq {x n l : Nat} (h : l = n) (hx : x ≤ n) : x ≤ l := h.symm ▸ hx

private theorem dm_sub1_lt {n l : Nat} (hpos : 0 < n) (hle : n ≤ l) : n - 1 < l :=
  Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) hle

private theorem dm_sub2_lt {n l : Nat} (hge2 : 2 ≤ n) (hle : n ≤ l) : n - 2 < l :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2) (by decide)) hle

private theorem dm_one_add_lt_na {i nb na : Nat} (hnbGe2 : 2 ≤ nb) (hi : i < na - nb) :
    1 + i < na := by
  have h1 : nb + i < na := Nat.add_comm i nb ▸ Nat.add_lt_of_lt_sub hi
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (by decide) hnbGe2) i) h1

private theorem dm_nb_add_lt_na {i nb na : Nat} (hi : i < na - nb) : nb + i < na :=
  Nat.add_comm i nb ▸ Nat.add_lt_of_lt_sub hi

private theorem dm_qcnt_succ_le {nb na : Nat} (hnbGe2 : 2 ≤ nb) (hle : nb ≤ na) :
    na - nb + 1 ≤ na := by
  have h1 : 1 ≤ nb := Nat.le_trans (by decide) hnbGe2
  calc na - nb + 1 ≤ na - nb + nb := Nat.add_le_add_left h1 _
    _ = na := Nat.sub_add_cancel hle

private theorem dm_ne_add_left {k i : Nat} (hne : i ≠ k) : 1 + i ≠ 1 + k :=
  fun h => hne (Nat.add_left_cancel h)

private theorem dm_nb_add_ne_one_add {k i nb : Nat} (hnbGe2 : 2 ≤ nb) (hki : k ≤ i) :
    1 + k ≠ nb + i :=
  Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 1 < 2) hnbGe2) hki)

private theorem dm_jloop_init_arith {u_top qLo qHi qNa aNorm pNaNb pNb pNa : Nat}
    (hNormA : u_top * pNa + qNa = aNorm)
    (hsp : qNa = qLo + pNaNb * qHi)
    (hpow : pNa = pNb * pNaNb) :
    aNorm = (u_top * pNb + qHi) * pNaNb + qLo := by
  rw [← hNormA, hsp, hpow, Nat.add_mul, ← Nat.mul_assoc u_top pNb pNaNb,
    Nat.mul_comm pNaNb qHi, Nat.add_comm qLo (qHi * pNaNb), Nat.add_assoc]

private theorem dm_jloop_zero_arith {aNorm qHi p64 D U qLo rem : Nat}
    (hMain : aNorm = (qHi * p64 * D + U) * 1 + 0)
    (hdm : U / D * D + rem = U) (hql : qLo = U / D) :
    aNorm = (qLo + p64 * qHi) * D + rem := by
  rw [hMain, Nat.mul_one, Nat.add_zero, Nat.add_mul, Nat.mul_comm p64 qHi,
    ← hdm, hql, Nat.add_left_comm (qHi * p64 * D), ← Nat.add_assoc]

private theorem dm_jloop_lt64 {j na nb : Nat} (hnb : 2 ≤ nb) (hj : j ≤ na - nb + 1)
    (hna : na < 2 ^ 64) : j < 2 ^ 64 := by
  by_cases hle : nb ≤ na
  · exact Nat.lt_of_le_of_lt (Nat.le_trans hj (dm_qcnt_succ_le hnb hle)) hna
  · have h0 : na - nb = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
    rw [h0, Nat.zero_add] at hj
    exact Nat.lt_of_le_of_lt hj (by decide : 1 < 2 ^ 64)

private theorem dm_pred_le_sub {j n : Nat} (h : j ≤ n + 1) : j - 1 ≤ n :=
  Nat.sub_le_of_le_add h

private theorem dm_jpred_add_le {j nb na : Nat} (hle : nb ≤ na) (hj : j - 1 ≤ na - nb) :
    j - 1 + nb ≤ na :=
  Nat.add_le_of_le_sub hle hj

private theorem dm_add_sub1_lt {j nb na l : Nat} (hle : j + nb ≤ na) (hnb : 2 ≤ nb)
    (hl : na ≤ l) : j + nb - 1 < l :=
  dm_sub1_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hnb (Nat.le_add_left nb j)))
    (Nat.le_trans hle hl)

private theorem dm_add_sub2_lt {j nb na l : Nat} (hle : j + nb ≤ na) (hnb : 2 ≤ nb)
    (hl : na ≤ l) : j + nb - 2 < l :=
  dm_sub2_lt (Nat.le_trans hnb (Nat.le_add_left nb j)) (Nat.le_trans hle hl)

private theorem dm_add_lt_pow64 {x nb na : Nat} (hle : x + nb ≤ na) (hna : na < 2 ^ 64) :
    x + nb < 2 ^ 64 := Nat.lt_of_le_of_lt hle hna

private theorem dm_ge_of_ge2 {x nb : Nat} (h : 2 ≤ nb) : 1 ≤ x + nb :=
  Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2) h) (Nat.le_add_left nb x)

private theorem dm_ge2_of_ge2 {x nb : Nat} (h : 2 ≤ nb) : 2 ≤ x + nb :=
  Nat.le_trans h (Nat.le_add_left nb x)

private theorem dm_eq_one_of_pred_zero {j : Nat} (hp : 0 < j) (hz : j - 1 = 0) : j = 1 :=
  Nat.le_antisymm (Nat.le_of_sub_eq_zero hz) hp

private theorem dm_pow64_succ (n : Nat) (h : 1 ≤ n) :
    2 ^ (64 * n) = 2 ^ (64 * (n - 1)) * 2 ^ 64 := by
  rw [← Nat.pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]

private theorem dm_pow64_succ_l (n : Nat) (h : 1 ≤ n) :
    2 ^ (64 * n) = 2 ^ 64 * 2 ^ (64 * (n - 1)) := by
  rw [Nat.mul_comm (2 ^ 64), dm_pow64_succ n h]

private theorem dm_pow64_sub1_sub2 (n : Nat) (h : 2 ≤ n) :
    2 ^ (64 * (n - 1)) = 2 ^ 64 * 2 ^ (64 * (n - 2)) := by
  have h1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le h
  have h2 := dm_pow64_succ_l (n - 1) h1
  rwa [Nat.sub_sub] at h2

private theorem dm_pow64_sub2 (n : Nat) (h : 2 ≤ n) :
    2 ^ (64 * n) = 2 ^ 64 * 2 ^ 64 * 2 ^ (64 * (n - 2)) := by
  rw [dm_pow64_succ_l n (Nat.le_trans (by decide) h), dm_pow64_sub1_sub2 n h, Nat.mul_assoc]

/-! ## 3. Tail: Un-Normalization, Quotient Shift-Down & Zero Upper Limbs (`divmodNb2Tail_wp`) -/

set_option linter.unusedVariables false in
private theorem divmodNb2Tail_wp {Γ : Env} {Q : Post []} {X : XPost}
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
  have hnbGe1 : 1 ≤ nb.toNat := Nat.le_trans (by decide) hnbGe2
  have hnbPos : 0 < nb.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 2) hnbGe2
  have hnaPos : 0 < na.toNat := Nat.lt_of_lt_of_le hnbPos hnbLeNa
  have hq0Lt : 0 < qXs.length := Nat.lt_of_lt_of_le hnaPos hnq
  unfold divmodNb2TailExpr
  refine LeanQbe.T.wp_join_group
    (fun (_ : Tup Val []) mR =>
      ∃ rFin : List (BitVec 64), rFin.length = rXs.length ∧
        limbsVal (rFin.take nb.toNat) = aVal % bVal ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rFin ⋆ R) mR)
    ?_ ?_
  · intro _ ⟨⟩ mR ⟨rFin, hrFinLen, hrFinVal, hmR⟩
    let qcntNat := na.toNat - nb.toNat
    have hqcntLt64 : qcntNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt
    have hqcntTo : (na - nb).toNat = qcntNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnbLeNa)
    have hqcntEq : na - nb = BitVec.ofNat 64 qcntNat := by
      apply BitVec.eq_of_toNat_eq
      rw [hqcntTo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqcntLt64]
    refine wp_step_sub_i64 ?_
    -- Shift-down loop: k = 0 .. qcnt, q[1 + k] = q[nb + k]
    refine wp_cursor_up_loop 0 qcntNat hqcntLt64 (α := List (BitVec 64))
      (fun kNat qCur mK =>
        ∃ (hkLe : kNat ≤ qcntNat) (hqL : qCur.length = qXs.length),
          (∀ i (hi : i < kNat),
            qCur[1 + i]'(hqL.symm ▸ Nat.lt_of_lt_of_le
              (dm_one_add_lt_na hnbGe2 (Nat.lt_of_lt_of_le hi hkLe)) hnq) =
            qXs[nb.toNat + i]'(Nat.lt_of_lt_of_le
              (dm_nb_add_lt_na (Nat.lt_of_lt_of_le hi hkLe)) hnq)) ∧
          (∀ i (hi1 : kNat ≤ i) (hi2 : i < qcntNat),
            qCur[nb.toNat + i]'(hqL.symm ▸ Nat.lt_of_lt_of_le (dm_nb_add_lt_na hi2) hnq) =
            qXs[nb.toNat + i]'(Nat.lt_of_lt_of_le (dm_nb_add_lt_na hi2) hnq)) ∧
          (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rFin ⋆ R) mK)
      (fun Jk hJk => wp_step_jump (hJk qXs mR (Nat.zero_le _)
        ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hmR⟩))
      ?_
    intro Jk kNat qCur mK hkLe hkLt64 hkToNat ⟨_, hqL, hDone, hRem, hmK⟩ hRecK
    dsimp only [Blocks.get_here]
    by_cases hkLt : kNat < qcntNat
    · have hultT : (BitVec.ofNat 64 kNat).ult (na - nb) = true := by
        rw [BitVec.ult, decide_eq_true_eq, hkToNat, hqcntTo]; exact hkLt
      have hsrcLt : nb.toNat + kNat < qCur.length :=
        hqL.symm ▸ Nat.lt_of_lt_of_le (dm_nb_add_lt_na hkLt) hnq
      have hdstLt : 1 + kNat < qCur.length :=
        hqL.symm ▸ Nat.lt_of_lt_of_le (dm_one_add_lt_na hnbGe2 hkLt) hnq
      refine wp_step_cmp_jnz_t hultT ?_
      refine wp_step_add_mul_add (wp_step_add_mul_add ?_)
      refine wp_ld_q4 (i := nb.toNat + kNat)
        (by dsimp only [Arg.val]; rw [bv64_add_ofNat, bv64_8, bv64_mul8_ofNat_eq])
        hsrcLt hmK ?_
      refine wp_st_q4 (i := 1 + kNat)
        (by dsimp only [Arg.val]; rw [bv64_1, bv64_ofNat_add, bv64_8, bv64_mul8_ofNat_eq])
        hdstLt hmK fun mPost hmPost => ?_
      refine wp_step_add_jump ?_
      dsimp only [Arg.val, vals] at hmPost ⊢
      refine hRecK (qCur.set (1 + kNat) (qCur[nb.toNat + kNat]'hsrcLt))
        mPost hkLt ⟨hkLt, (List.length_set ..).trans hqL, ?_, ?_, hmPost⟩
      · intro i hi
        by_cases heq : i = kNat
        · subst heq; rw [List.getElem_set_self, hRem i (Nat.le_refl _) hkLt]
        · rw [List.getElem_set_ne (Ne.symm (dm_ne_add_left heq))]
          exact hDone i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)
      · intro i hi1 hi2
        rw [List.getElem_set_ne (dm_nb_add_ne_one_add hnbGe2 (Nat.le_trans (Nat.le_succ kNat) hi1))]
        exact hRem i (Nat.le_trans (Nat.le_succ kNat) hi1) hi2
    · have hkEqCnt : kNat = qcntNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hkLt)
      have hultF : (BitVec.ofNat 64 kNat).ult (na - nb) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hkToNat, hqcntTo]; exact hkLt
      refine wp_step_cmp_jnz_f hultF ?_
      subst hkEqCnt
      refine wp_step_mul_add (wp_st_q4 (i := 0)
        (by dsimp only [Arg.val]; rw [bv64_0, bv64_8, BitVec.zero_mul, BitVec.add_zero])
        (hqL.symm ▸ hq0Lt) hmK fun m0 hm0 => ?_)
      dsimp only [Arg.val] at hm0
      let qSet0 := qCur.set 0 q_lo
      have hqSet0L : qSet0.length = qXs.length := (List.length_set ..).trans hqL
      have hqcnt1Le : qcntNat + 1 ≤ na.toNat := dm_qcnt_succ_le hnbGe2 hnbLeNa
      have hqSet0Val :
          limbsVal (qSet0.take (qcntNat + 1)) = q_lo.toNat + 2 ^ 64 * qHiVal := by
        have hsp := limbsVal_slice_split qSet0 0 1 (qcntNat + 1)
          (Nat.le_add_left 1 qcntNat) (Nat.zero_add _ ▸ Nat.le_trans hqcnt1Le (hqSet0L.symm ▸ hnq))
        rw [List.drop_zero, Nat.zero_add, Nat.add_sub_cancel, Nat.mul_one] at hsp
        have h0 : limbsVal (qSet0.take 1) = q_lo.toNat := by
          rw [limbsVal_take_one_eq (hqSet0L.symm ▸ hq0Lt)]
          dsimp only [qSet0]; rw [List.getElem_set_self]
        have hdrop : (qSet0.drop 1).take qcntNat = (qXs.drop nb.toNat).take qcntNat := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_drop, hqSet0L, List.length_take, List.length_drop,
              Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_comm 1 qcntNat ▸
                Nat.le_trans hqcnt1Le hnq)),
              Nat.min_eq_left (Nat.le_sub_of_add_le'
                (Nat.add_sub_of_le hnbLeNa ▸ hnq))]
          · intro i h1 _
            have hi : i < qcntNat := Nat.lt_of_lt_of_le h1 (List.length_take_le _ _)
            simp only [List.getElem_take, List.getElem_drop, qSet0]
            rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Nat.le_add_right 1 i)))]
            exact hDone i hi
        rwa [h0, hdrop] at hsp
      -- Zero loop: z = qcnt + 1 .. na, q[z] = 0
      refine wp_step_add_i64 ?_
      refine wp_cursor_up_loop (qcntNat + 1) na.toNat na.isLt (α := List (BitVec 64))
        (fun zNat qZ mZ =>
          qZ.length = qXs.length ∧
          limbsVal (qZ.take zNat) = q_lo.toNat + 2 ^ 64 * qHiVal ∧
          (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qZ ⋆ array64 r rFin ⋆ R) mZ)
        (fun Jz hJz => by
          have hinit : na - nb + 1#64 = BitVec.ofNat 64 (qcntNat + 1) := by
            rw [hqcntEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          refine wp_step_jump ?_
          dsimp only [Arg.val, vals]; rw [bv64_1, hinit]
          exact hJz qSet0 _ hqcnt1Le ⟨hqSet0L, hqSet0Val, hm0⟩)
        ?_
      intro Jz zNat qZ mZ hzLe _ hzToNat ⟨hqZL, hqZVal, hmZ⟩ hRecZ
      dsimp only [Blocks.get_here]
      by_cases hzLt : zNat < na.toNat
      · have hzLtQ : zNat < qZ.length := hqZL.symm ▸ Nat.lt_of_lt_of_le hzLt hnq
        refine wp_step_cmp_jnz_t (dm_ult_true_bv hzLt) ?_
        refine wp_step_mul_add (wp_st_q4 (i := zNat)
          (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq]) hzLtQ hmZ fun mZ' hmZ' => ?_)
        refine wp_step_add_jump ?_
        dsimp only [Arg.val, vals] at hmZ' ⊢
        refine hRecZ (qZ.set zNat 0#64) mZ' hzLt ⟨(List.length_set ..).trans hqZL, ?_, hmZ'⟩
        rw [limbsVal_take_succ_set hzLtQ, hqZVal, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.mul_zero, Nat.add_zero]
      · refine wp_step_cmp_jnz_f (dm_ult_false_bv hzLt (Nat.lt_of_le_of_lt hzLe na.isLt)) ?_
        have hzEqNa : zNat = na.toNat := Nat.le_antisymm hzLe (Nat.le_of_not_lt hzLt)
        subst hzEqNa
        rw [wp_ret]
        exact hQ qZ rFin mZ hqZL hrFinLen (hqZVal.trans hqDiv) hrFinVal hmZ
  · -- Un-normalize `q[0..nb)` into `r[0..nb)`
    intro Jr hJr
    by_cases hs0 : s = 0#64
    · refine wp_step_cmp_jnz_t (by dsimp only [Arg.val, CmpOp.evalBits]; rw [hs0]; rfl) ?_
      have hrEq0 : limbsVal (qXs.take nb.toNat) = aVal % bVal := by
        rw [hs0, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.pow_zero, Nat.div_one] at hrMod
        exact hrMod
      refine divmod_copy_loop_wp (sep4_pull_qr .. ▸ hm) (Nat.le_trans hnbLeNa hnq) hnr
        fun rCur mI hrL hrVal hmI => ?_
      refine wp_step_jump (hJr () mI ⟨rCur, hrL, hrVal.trans hrEq0, (sep4_pull_qr ..).symm ▸ hmI⟩)
    · refine wp_step_cmp_jnz_f
        (by dsimp only [Arg.val, CmpOp.evalBits]; exact beq_false_of_ne hs0) ?_
      have hsPos : 0 < s.toNat := bv64_toNat_pos_of_ne hs0
      have h64s : (64#64 - s).toNat = 64 - s.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by change s.toNat ≤ 64; exact Nat.le_of_lt hsLt64))
      have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt64
      have h64sMod : (64#64 - s).toNat % 64 = 64 - s.toNat := by
        rw [h64s, Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 64) hsPos)]
      have hnbLeQ : nb.toNat ≤ qXs.length := Nat.le_trans hnbLeNa hnq
      refine wp_step_sub_i64 ?_
      refine wp_cursor_up_loop 0 (nb.toNat - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) nb.isLt)
        (α := List (BitVec 64))
        (fun iNat rCur mI =>
          ∃ (hiLe : iNat ≤ nb.toNat - 1) (hrL : rCur.length = rXs.length),
            (∀ k (hk : k < iNat),
              rCur[k]'(hrL.symm ▸ Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_le hk (Nat.le_trans hiLe (Nat.sub_le _ _))) hnr) =
                ((qXs[k]'(Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le hk (Nat.le_trans hiLe (Nat.sub_le _ _))) hnbLeQ)) >>> s.toNat)
                |||
                ((qXs[k + 1]'(Nat.lt_of_lt_of_le
                  (Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le hk hiLe)) hnbLeQ)) <<<
                  (64 - s.toNat))) ∧
            (array64 q qXs ⋆ (array64 r rCur ⋆ (array64 a aXs ⋆ (array64 b bXs ⋆ R)))) mI)
        (fun Ji hJi => wp_step_jump (hJi rXs m (Nat.zero_le _)
          ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), sep4_pull_qr .. ▸ hm⟩))
        ?_
      intro Ji iNat rCur mI hiLe _ hiToNat ⟨_, hrL, hShr, hmI⟩ hRecI
      dsimp only [Blocks.get_here]
      have hi1Eq : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      have hi1LeNb : iNat + 1 ≤ nb.toNat := Nat.add_le_of_le_sub hnbGe1 hiLe
      have hi1ToNat : (BitVec.ofNat 64 iNat + 1#64).toNat = iNat + 1 := by
        rw [hi1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi1LeNb nb.isLt)]
      refine wp_step_add_i64 ?_
      by_cases hiLt : iNat + 1 < nb.toNat
      · have hultT : (BitVec.ofNat 64 iNat + 1#64).ult nb = true := by
          rw [BitVec.ult, decide_eq_true_eq, hi1ToNat]; exact hiLt
        have hiLtQ : iNat < qXs.length := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hiLt) hnbLeQ
        have hi1LtQ : iNat + 1 < qXs.length := Nat.lt_of_lt_of_le hiLt hnbLeQ
        have hiLtR : iNat < rCur.length :=
          hrL.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hiLt) hnr
        refine wp_step_cmp_jnz_t
          (by dsimp only [Arg.val, CmpOp.evalBits]; rw [bv64_1]; exact hultT) ?_
        refine wp_step_mul_add (wp_step_mul_add (wp_load_array64 (i := iNat)
          (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq]) hiLtQ hmI ?_))
        refine wp_step_lshr_i64 (wp_step_add_mul_add (wp_load_array64 (i := iNat + 1)
          (by dsimp only [Arg.val]; rw [bv64_1, hi1Eq, bv64_8, bv64_mul8_ofNat_eq]) hi1LtQ hmI ?_))
        refine wp_step_shl_i64 (wp_step_or_i64 (wp_store_array64 (base := r) (xs := rCur)
          (i := iNat) (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq])
          hiLtR (sep_comm_l (array64 q qXs) (array64 r rCur) _ ▸ hmI) fun mI' hmI' => ?_))
        refine wp_step_add_jump ?_
        dsimp only [Arg.val, vals] at hmI' ⊢
        rw [hsMod, show (64 : BitVec 64) = 64#64 from rfl, h64sMod] at hmI'
        refine hRecI (rCur.set iNat _) mI' (Nat.le_pred_of_lt hiLt)
          ⟨Nat.le_pred_of_lt hiLt, (List.length_set ..).trans hrL, ?_,
            sep_comm_l (array64 r _) (array64 q qXs) _ ▸ hmI'⟩
        intro k hk
        by_cases heq : k = iNat
        · subst heq; rw [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm heq)]
          exact hShr k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq)
      · have hiEqTop : iNat = nb.toNat - 1 :=
          Nat.le_antisymm hiLe (Nat.le_of_not_lt fun h => hiLt (Nat.add_lt_of_lt_sub h))
        have hultF : (BitVec.ofNat 64 iNat + 1#64).ult nb = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hi1ToNat]; exact hiLt
        refine wp_step_cmp_jnz_f
          (by dsimp only [Arg.val, CmpOp.evalBits]; rw [bv64_1]; exact hultF) ?_
        subst hiEqTop
        have hnb1Eq : nb - 1#64 = BitVec.ofNat 64 (nb.toNat - 1) := bv64_sub_ofNat hnbGe1
        have hnb1LtQ : nb.toNat - 1 < qXs.length := dm_sub1_lt hnbPos hnbLeQ
        have hnb1LtR : nb.toNat - 1 < rCur.length := hrL.symm ▸ dm_sub1_lt hnbPos hnr
        refine wp_step_sub_i64 (wp_step_mul_add (wp_step_sub_i64 (wp_step_mul_add
          (wp_load_array64 (i := nb.toNat - 1)
            (by dsimp only [Arg.val]; rw [bv64_1, hnb1Eq, bv64_8, bv64_mul8_ofNat_eq])
            hnb1LtQ hmI ?_))))
        refine wp_step_lshr_i64 (wp_store_array64 (base := r) (xs := rCur) (i := nb.toNat - 1)
          (by dsimp only [Arg.val]; rw [bv64_1, hnb1Eq, bv64_8, bv64_mul8_ofNat_eq])
          hnb1LtR (sep_comm_l (array64 q qXs) (array64 r rCur) _ ▸ hmI) fun mF hmF => ?_)
        refine wp_step_jump ?_
        dsimp only [Arg.val, vals] at hmF ⊢
        rw [hsMod] at hmF
        let rFin := rCur.set (nb.toNat - 1) ((qXs[nb.toNat - 1]'hnb1LtQ) >>> s.toNat)
        have hmF4 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rFin ⋆ R) mF :=
          (sep4_pull_qr ..).symm ▸ (sep_comm_l (array64 r _) (array64 q qXs) _ ▸ hmF)
        refine hJr () mF ⟨rFin, (List.length_set ..).trans hrL, ?_, hmF4⟩
        have hshr := limbsVal_shr_exact qXs rFin nb.toNat s.toNat hnbPos hsLt64
          hnbLeQ ((List.length_set ..).trans hrL ▸ hnr)
          (by dsimp only [rFin]; rw [List.getElem_set_self])
          (fun k hk => by
            dsimp only [rFin]
            rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_sub_of_add_lt hk))]
            exact hShr k (Nat.lt_sub_of_add_lt hk))
        exact hshr.trans hrMod

/-! ## 4. `submul_1` (4× + 1× Tail) + Pointer-Walk `add_in_place` (`divmodNb2Submul_wp`) -/

private theorem dm_submul_inv_step {step : Nat}
    {qw qw' q0 q0' rw_ rw' bw bw' qh w q0_win qw_win : Nat} {i : Nat}
    (hInv : qw + qh * rw_ = q0 + 2 ^ (64 * i) * bw)
    (hStep : (2 ^ (64 * i) * qw_win + qh * (2 ^ (64 * i) * w)) + 2 ^ (64 * i) * bw =
      2 ^ (64 * i) * q0_win + 2 ^ (64 * i) * (2 ^ (64 * step) * bw'))
    (hqw : qw' = qw + 2 ^ (64 * i) * qw_win)
    (hq0 : q0' = q0 + 2 ^ (64 * i) * q0_win)
    (hrw : rw' = rw_ + 2 ^ (64 * i) * w) :
    qw' + qh * rw' = q0' + 2 ^ (64 * (i + step)) * bw' := by
  rw [hqw, hq0, hrw, Nat.mul_add qh rw_, two_pow_mul_add, Nat.mul_assoc]
  have h1 : (qw + 2 ^ (64 * i) * qw_win) + (qh * rw_ + qh * (2 ^ (64 * i) * w)) +
      2 ^ (64 * i) * bw =
      (qw + qh * rw_) + ((2 ^ (64 * i) * qw_win + qh * (2 ^ (64 * i) * w)) +
        2 ^ (64 * i) * bw) := by ac_rfl
  have h2 : (q0 + 2 ^ (64 * i) * q0_win) + 2 ^ (64 * i) * (2 ^ (64 * step) * bw') +
      2 ^ (64 * i) * bw =
      (q0 + 2 ^ (64 * i) * bw) + (2 ^ (64 * i) * q0_win +
        2 ^ (64 * i) * (2 ^ (64 * step) * bw')) := by ac_rfl
  apply Nat.add_right_cancel (m := 2 ^ (64 * i) * bw)
  rw [h1, h2, hInv, hStep]

private theorem sep_submul_split (A B Qlo Qw Qhi Rw Rt R : Mem 64 → Prop) :
    (A ⋆ B ⋆ (Qlo ⋆ Qw ⋆ Qhi) ⋆ (Rw ⋆ Rt) ⋆ R) =
      (Qw ⋆ (Rw ⋆ (A ⋆ B ⋆ Qlo ⋆ Qhi ⋆ Rt ⋆ R))) := by
  simp only [sep_assoc]
  rw [sep_comm_l Qlo Qw, sep_comm_l B Qw, sep_comm_l A Qw,
    sep_comm_l Qhi Rw, sep_comm_l Qlo Rw, sep_comm_l B Rw, sep_comm_l A Rw]

private theorem submul_reassemble {a b q r : BitVec 64}
    {aXs bXs qXs rXs qWin : List (BitVec 64)} {j nb : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hjNb : j.toNat + nb.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hqWLen : qWin.length = nb.toNat)
    (hm' : (array64 (q + 8#64 * j) qWin ⋆ (array64 r (rXs.take nb.toNat) ⋆
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q (qXs.take j.toNat) ⋆
        array64 (q + BitVec.ofNat 64 (8 * (j.toNat + nb.toNat)))
          (qXs.drop (j.toNat + nb.toNat)) ⋆
        array64 (r + BitVec.ofNat 64 (8 * nb.toNat)) (rXs.drop nb.toNat) ⋆ R))) m') :
    let qMid := qXs.take j.toNat ++ qWin ++ qXs.drop (j.toNat + nb.toNat)
    qMid.length = qXs.length ∧
    qMid.take j.toNat = qXs.take j.toNat ∧
    (qMid.drop j.toNat).take nb.toNat = qWin ∧
    qMid.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qMid ⋆ array64 r rXs ⋆ R) m' := by
  let qLo := qXs.take j.toNat
  let qHi := qXs.drop (j.toNat + nb.toNat)
  have hjLe : j.toNat ≤ qXs.length := Nat.le_trans (Nat.le_add_right _ _) hjNb
  have hqLoLen : qLo.length = j.toNat := List.length_take_of_le hjLe
  have hqHiLen : qHi.length = qXs.length - (j.toNat + nb.toNat) := List.length_drop
  let qMid := qLo ++ qWin ++ qHi
  have hlen : qMid.length = qXs.length := by
    dsimp only [qMid]
    rw [List.length_append, List.length_append, hqLoLen, hqWLen, hqHiLen, Nat.add_sub_of_le hjNb]
  have htk : qMid.take j.toNat = qXs.take j.toNat := by
    dsimp only [qMid]
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hqLoLen.symm),
      List.take_of_length_le (Nat.le_of_eq hqLoLen)]
  have hwin : (qMid.drop j.toNat).take nb.toNat = qWin := by
    dsimp only [qMid]
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hqLoLen.symm),
      ← hqLoLen, List.drop_length, List.nil_append,
      List.take_append_of_le_length (Nat.le_of_eq hqWLen.symm),
      List.take_of_length_le (Nat.le_of_eq hqWLen)]
  have hdr : qMid.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) := by
    dsimp only [qMid, qHi]
    rw [List.drop_append, List.length_append, hqLoLen, hqWLen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [List.length_append, hqLoLen, hqWLen]; exact Nat.le_refl _),
      List.nil_append]
  have hmem : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qMid ⋆ array64 r rXs ⋆ R) m' := by
    have hjq := array64_join3 q qLo qWin qHi j.toNat nb.toNat hqLoLen hqWLen
    have hjr := array64_split2 r rXs nb.toNat hnr
    rw [← hjq, hjr, sep_submul_split]
    rw [bv64_8_mul_eq] at hm'
    exact hm'
  exact ⟨hlen, htk, hwin, hdr, hmem⟩

private theorem submul_drop4_elems {qWin4 qWin0 : List (BitVec 64)} {i nb : Nat}
    (hqW4L : qWin4.length = nb) (hqWin0Len : qWin0.length = nb)
    (h4Le : i + 4 ≤ nb) (hDrop4 : qWin4.drop i = qWin0.drop i) :
    qWin4[i]'(hqW4L.symm ▸ lt_add4_0 h4Le) = qWin0[i]'(hqWin0Len.symm ▸ lt_add4_0 h4Le) ∧
    (∀ v0, (qWin4.set i v0)[i + 1]'((List.length_set ..).trans hqW4L ▸ lt_add4_1 h4Le) =
      qWin0[i + 1]'(hqWin0Len.symm ▸ lt_add4_1 h4Le)) ∧
    (∀ v0 v1, ((qWin4.set i v0).set (i + 1) v1)[i + 2]'(
      (List.length_set ..).trans ((List.length_set ..).trans hqW4L) ▸ lt_add4_2 h4Le) =
      qWin0[i + 2]'(hqWin0Len.symm ▸ lt_add4_2 h4Le)) ∧
    (∀ v0 v1 v2, (((qWin4.set i v0).set (i + 1) v1).set (i + 2) v2)[i + 3]'(
      (List.length_set ..).trans ((List.length_set ..).trans
        ((List.length_set ..).trans hqW4L)) ▸ lt_add4_3 h4Le) =
      qWin0[i + 3]'(hqWin0Len.symm ▸ lt_add4_3 h4Le)) := by
  have h04 := lt_add4_0 h4Le; have h14 := lt_add4_1 h4Le
  have h24 := lt_add4_2 h4Le; have h34 := lt_add4_3 h4Le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun l => l[0]?) hDrop4
    rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (hqW4L.symm ▸ h04),
      List.getElem?_eq_getElem (hqWin0Len.symm ▸ h04)] at h
    exact Option.some.inj h
  · intro v0
    rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]
    have h := congrArg (fun l => l[1]?) hDrop4
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (hqW4L.symm ▸ h14),
      List.getElem?_eq_getElem (hqWin0Len.symm ▸ h14)] at h
    exact Option.some.inj h
  · intro v0 v1
    rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self (i + 1))),
      List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))]
    have h := congrArg (fun l => l[2]?) hDrop4
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (hqW4L.symm ▸ h24),
      List.getElem?_eq_getElem (hqWin0Len.symm ▸ h24)] at h
    exact Option.some.inj h
  · intro v0 v1 v2
    rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self (i + 2))),
      List.getElem_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) i)),
      List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3)))]
    have h := congrArg (fun l => l[3]?) hDrop4
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (hqW4L.symm ▸ h34),
      List.getElem?_eq_getElem (hqWin0Len.symm ▸ h34)] at h
    exact Option.some.inj h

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
    (qMid[j + nb - 1]'(dm_add_sub1_lt hjNb hnbGe2 (Nat.le_of_eq hqMidL.symm))).toNat *
        2 ^ (64 * (nb - 1)) +
      limbsVal ((qXs'.drop j).take (nb - 1)) = U % D := by
  dsimp only
  have hnbGe1 : 1 ≤ nb := Nat.le_trans (by decide) hnbGe2
  have hnbPos : 0 < nb := Nat.lt_of_lt_of_le (by decide : 0 < 2) hnbGe2
  have htopLt : j + nb - 1 < qMid.length :=
    dm_add_sub1_lt hjNb hnbGe2 (Nat.le_of_eq hqMidL.symm)
  have hnb1Lt : nb - 1 < nb := Nat.sub_lt hnbPos Nat.one_pos
  have hnb1LtFin : nb - 1 < qFin.length := hqFinL.symm ▸ hnb1Lt
  have htopElem : qMid[j + nb - 1]'htopLt = qFin[nb - 1]'hnb1LtFin := by
    have h := congrArg (fun l => l[nb - 1]?) hqMidWin
    rw [List.getElem?_take_of_lt hnb1Lt, List.getElem?_drop,
      ← Nat.add_sub_assoc hnbGe1 j,
      List.getElem?_eq_getElem htopLt, List.getElem?_eq_getElem hnb1LtFin] at h
    exact Option.some.inj h
  have hjLeTop : j ≤ j + nb - 1 := by
    rw [Nat.add_sub_assoc hnbGe1 j]; exact Nat.le_add_right j (nb - 1)
  have htopLtEnd : j + nb - 1 < j + nb :=
    Nat.sub_lt (Nat.lt_of_lt_of_le hnbPos (Nat.le_add_left nb j)) Nat.one_pos
  refine ⟨by rw [list_take_set_of_le _ _ _ _ hjLeTop, hqMidTk],
    by rw [List.drop_set_of_lt htopLtEnd, hqMidDr], ?_⟩
  rw [htopElem]
  have hsub : ((qMid.set (j + nb - 1) qhFin).drop j).take (nb - 1) = qFin.take (nb - 1) := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_set, hqMidL,
        List.length_take, hqFinL,
        Nat.min_eq_left (Nat.le_trans (Nat.sub_le nb 1) (Nat.le_sub_of_add_le' hjNb)),
        Nat.min_eq_left (Nat.sub_le nb 1)]
    · intro k hk1 _
      have hkLt : k < nb - 1 := Nat.lt_of_lt_of_le hk1 (List.length_take_le _ _)
      have hkLtNb : k < nb := Nat.lt_trans hkLt hnb1Lt
      have hjkLtMid : j + k < qMid.length :=
        hqMidL.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLtNb j) hjNb
      have hne : j + nb - 1 ≠ j + k := by
        rw [Nat.add_sub_assoc hnbGe1 j]
        exact Nat.ne_of_gt (Nat.add_lt_add_left hkLt j)
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_set_ne hne]
      have h := congrArg (fun l => l[k]?) hqMidWin
      rw [List.getElem?_take_of_lt hkLtNb, List.getElem?_drop,
        List.getElem?_eq_getElem hjkLtMid, List.getElem?_eq_getElem (hqFinL.symm ▸ hkLtNb)] at h
      exact Option.some.inj h
  rw [hsub]
  have hsp := limbsVal_take_succ (xs := qFin) (i := nb - 1) hnb1LtFin
  rw [Nat.sub_add_cancel hnbGe1,
    List.take_of_length_le (Nat.le_of_eq hqFinL)] at hsp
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
      have hsubLt : sAdd - 2 ^ (64 * nb) < 2 ^ (64 * nb) :=
        Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hUnewLt hDlt)
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsubLt, Nat.sub_add_cancel hge]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hge)]
  have ⟨h1, h2, _⟩ :=
    (divmod_qstep_exact hDpos hDlt hUnewLt hUaddLt hqBounds hSubEq hAddTriv).2 hbwLe
  exact ⟨h1, h2⟩

private theorem wp_submul_r0 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c8 base qh bw : Arg Val i64} {cIn : Arg Val .bool}
    {k : Tup Val [i64, i64] → Tup Val [i64, .bool] → Expr Val Cont []}
    (hr : base.val + idx.val * c8.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X
      (let rv := rWin[i]'hi
       let lo := rv * qh.val
       let hiV := BitVec.ofNat 64 (rv.toNat * qh.val.toNat / 2 ^ 64)
       k (lo, hiV, ()) (lo + bw.val + BitVec.ofNat 64 cIn.val.toNat,
         p2AddcCarry 64 lo bw.val cIn.val, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (idx, c8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) fun rv =>
       .let_ (Op.mk (.umulw 64) (.var rv, qh, ())) fun pm =>
       .let_ (Op.mk (.addc 64) (.var pm.1, bw, cIn, ())) fun pa =>
       k pm pa) m :=
  wp_ma_ld_rw hr hi hm (wp_step_umulw_64 (wp_step_addc_p2 hk))

private theorem wp_submul_rd {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c8 base qh bw : Arg Val i64} {cIn : Arg Val .bool}
    {k : Tup Val [i64, i64] → Tup Val [i64, .bool] → Expr Val Cont []}
    (hr : base.val + (x.val + y.val) * c8.val = r + BitVec.ofNat 64 (8 * i)) (hi : i < rWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : wp Γ Q X
      (let rv := rWin[i]'hi
       let lo := rv * qh.val
       let hiV := BitVec.ofNat 64 (rv.toNat * qh.val.toNat / 2 ^ 64)
       k (lo, hiV, ()) (lo + bw.val + BitVec.ofNat 64 cIn.val.toNat,
         p2AddcCarry 64 lo bw.val cIn.val, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (x, y, ())) fun p0 =>
       .let_ (Op.mk (.mul i64) (.var p0.1, c8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) fun rv =>
       .let_ (Op.mk (.umulw 64) (.var rv, qh, ())) fun pm =>
       .let_ (Op.mk (.addc 64) (.var pm.1, bw, cIn, ())) fun pa =>
       k pm pa) m :=
  wp_ama_ld_rw hr hi hm (wp_step_umulw_64 (wp_step_addc_p2 hk))

private theorem wp_submul_q0 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {idx c8 base tv : Arg Val i64} {brIn : Arg Val .bool}
    {k : Tup Val [i64, .bool] → Expr Val Cont []}
    (hq : base.val + idx.val * c8.val = qj + BitVec.ofNat 64 (8 * i)) (hi : i < qWin.length)
    (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : let qv := qWin[i]'hi
      let ov := qv - tv.val - BitVec.ofNat 64 brIn.val.toNat
      let br := p2SubbBorrow 64 qv tv.val brIn.val
      ∀ m', (array64 qj (qWin.set i ov) ⋆ (array64 r rWin ⋆ R)) m' →
        wp Γ Q X (k (ov, br, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (idx, c8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) fun qv =>
       .let_ (Op.mk (.subb 64) (.var qv, tv, brIn, ())) fun ps =>
       .let_ (Op.mk (.mul i64) (idx, c8, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (base, .var q1.1, ())) fun q2 =>
       .store (.var ps.1) (.var q2.1) (k ps)) m :=
  wp_ma_ld_qw hq hi hm (wp_step_subb_p2 (wp_ma_st_qw hq hi hm hk))

private theorem wp_submul_qd {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {qj r : BitVec 64} {qWin rWin : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {x y c8 base tv : Arg Val i64} {brIn : Arg Val .bool}
    {k : Tup Val [i64, .bool] → Expr Val Cont []}
    (hq : base.val + (x.val + y.val) * c8.val = qj + BitVec.ofNat 64 (8 * i))
    (hi : i < qWin.length) (hm : (array64 qj qWin ⋆ (array64 r rWin ⋆ R)) m)
    (hk : let qv := qWin[i]'hi
      let ov := qv - tv.val - BitVec.ofNat 64 brIn.val.toNat
      let br := p2SubbBorrow 64 qv tv.val brIn.val
      ∀ m', (array64 qj (qWin.set i ov) ⋆ (array64 r rWin ⋆ R)) m' →
        wp Γ Q X (k (ov, br, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (x, y, ())) fun p0 =>
       .let_ (Op.mk (.mul i64) (.var p0.1, c8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) fun qv =>
       .let_ (Op.mk (.subb 64) (.var qv, tv, brIn, ())) fun ps =>
       .let_ (Op.mk (.add i64) (x, y, ())) fun q0 =>
       .let_ (Op.mk (.mul i64) (.var q0.1, c8, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (base, .var q1.1, ())) fun q2 =>
       .store (.var ps.1) (.var q2.1) (k ps)) m :=
  wp_ama_ld_qw hq hi hm (wp_step_subb_p2 (wp_ama_st_qw hq hi hm hk))

set_option linter.unusedVariables false in
private theorem divmodNb2Submul_wp {Γ : Env} {Q : Post []} {X : XPost}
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
        (qXs'[j.toNat + nb.toNat - 1]'(dm_add_sub1_lt (Nat.le_trans hjNbLe hnq) hnbGe2
          (Nat.le_of_eq hqLen'.symm))).toNat = U / D ∧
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
  have hjNbQ : j.toNat + nb.toNat ≤ qXs.length := Nat.le_trans hjNbLe hnq
  have hqjEq : qj = q + BitVec.ofNat 64 (8 * j.toNat) := by
    dsimp only [qj]; rw [bv64_8_mul_eq]
  have hqLoLen : qLo.length = j.toNat :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hjNbQ)
  have hqWin0Len : qWin0.length = nb.toNat := by
    dsimp only [qWin0]
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hjNbQ)]
  have hrWinLen : rWin.length = nb.toNat := List.length_take_of_le hnr
  have hDlt : D < 2 ^ (64 * nb.toNat) := by
    have h := limbsVal_lt_pow rWin
    rwa [hrWinLen] at h
  let Rframe : Mem 64 → Prop :=
    array64 a aXs ⋆ array64 b bXs ⋆ array64 q qLo ⋆
    array64 (q + BitVec.ofNat 64 (8 * (j.toNat + nb.toNat))) qHi ⋆
    array64 (r + BitVec.ofNat 64 (8 * nb.toNat)) rTail ⋆ R
  have hmSplit : (array64 qj qWin0 ⋆ (array64 r rWin ⋆ Rframe)) m := by
    rw [array64_split3 q qXs j.toNat nb.toNat hjNbQ, array64_split2 r rXs nb.toNat hnr,
      sep_submul_split] at hm
    rwa [hqjEq]
  unfold divmodNb2SubmulExpr
  refine wp_step_mul_add ?_
  -- 1. 4× split-chain `submul_1` loop: state = (borrow, i)
  refine rt_wp_loop_inv
    (fun (bi : Tup Val [i64, i64]) m4 =>
      ∃ (iNat : Nat) (qWin : List (BitVec 64)),
        iNat ≤ nb.toNat ∧ bi.2.1 = BitVec.ofNat 64 iNat ∧ qWin.length = nb.toNat ∧
        qWin.drop iNat = qWin0.drop iNat ∧
        limbsVal (qWin.take iNat) + qh.toNat * limbsVal (rWin.take iNat) =
          limbsVal (qWin0.take iNat) + 2 ^ (64 * iNat) * bi.1.toNat ∧
        (array64 qj qWin ⋆ (array64 r rWin ⋆ Rframe)) m4)
    (fun (bi : Tup Val [i64, i64]) _ => nb.toNat - bi.2.1.toNat)
    (fun J4 hJ4 => wp_step_jump (hJ4 (0#64, 0#64, ()) m
      ⟨0, qWin0, Nat.zero_le _, rfl, hqWin0Len, rfl,
        by simp only [List.take_zero, limbsVal_nil, Nat.mul_zero, BitVec.toNat_ofNat,
          Nat.zero_mod, Nat.add_zero],
        hmSplit⟩))
    ?_
  intro J4 ⟨bw4, i4Bv, ⟨⟩⟩ m4 ⟨i4Nat, qWin4, hi4Le, hi4Eq, hqW4L, hDrop4, hInv4, hm4⟩ hRec4
  dsimp only [Blocks.get_here] at hi4Eq ⊢; subst i4Bv
  have hi4Lt64 : i4Nat < 2 ^ 64 := Nat.lt_of_le_of_lt hi4Le nb.isLt
  have hi4ToNat : (BitVec.ofNat 64 i4Nat).toNat = i4Nat := bv64_toNat_ofNat_lt hi4Lt64
  have hi4p1 : BitVec.ofNat 64 i4Nat + 1#64 = BitVec.ofNat 64 (i4Nat + 1) := bv64_ofNat_add _ 1
  have hi4p2 : BitVec.ofNat 64 i4Nat + 2#64 = BitVec.ofNat 64 (i4Nat + 2) := bv64_ofNat_add _ 2
  have hi4p3 : BitVec.ofNat 64 i4Nat + 3#64 = BitVec.ofNat 64 (i4Nat + 3) := bv64_ofNat_add _ 3
  have hi4p4 : BitVec.ofNat 64 i4Nat + 4#64 = BitVec.ofNat 64 (i4Nat + 4) := bv64_ofNat_add _ 4
  have hi4p4Lt64 : i4Nat + 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hi4Le hnbMax) 4) (by decide)
  have hi4p4ToNat : (BitVec.ofNat 64 i4Nat + 4#64).toNat = i4Nat + 4 := by
    rw [hi4p4, bv64_toNat_ofNat_lt hi4p4Lt64]
  refine wp_step_add_i64 ?_
  by_cases h4Le : i4Nat + 4 ≤ nb.toNat
  · have huleT : (BitVec.ofNat 64 i4Nat + 4#64).ule nb = true := by
      rw [BitVec.ule, decide_eq_true_eq, hi4p4ToNat]; exact h4Le
    refine wp_step_cmp_jnz_t (by dsimp only [Arg.val, CmpOp.evalBits]; rw [bv64_4]; exact huleT) ?_
    have hR4 : i4Nat + 4 ≤ rWin.length := hrWinLen ▸ h4Le
    have hQ4 : i4Nat + 4 ≤ qWin0.length := hqWin0Len ▸ h4Le
    have hQ4c : i4Nat + 4 ≤ qWin4.length := hqW4L ▸ h4Le
    refine wp_submul_r0 (i := i4Nat)
      (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq]) (lt_add4_0 hR4) hm4 ?_
    refine wp_submul_rd (i := i4Nat + 1)
      (by dsimp only [Arg.val]; rw [bv64_1, bv64_8, hi4p1, bv64_mul8_ofNat_eq])
      (lt_add4_1 hR4) hm4 ?_
    refine wp_submul_rd (i := i4Nat + 2)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_8, hi4p2, bv64_mul8_ofNat_eq])
      (lt_add4_2 hR4) hm4 ?_
    refine wp_submul_rd (i := i4Nat + 3)
      (by dsimp only [Arg.val]; rw [bv64_3, bv64_8, hi4p3, bv64_mul8_ofNat_eq])
      (lt_add4_3 hR4) hm4 ?_
    refine wp_step_addc_p2 ?_
    refine wp_submul_q0 (i := i4Nat)
      (by dsimp only [Arg.val, qj]; rw [bv64_8, bv64_mul8_ofNat_eq]) (lt_add4_0 hQ4c) hm4
      fun m4a hm4a => ?_
    refine wp_submul_qd (i := i4Nat + 1)
      (by dsimp only [Arg.val, qj]; rw [bv64_1, bv64_8, hi4p1, bv64_mul8_ofNat_eq])
      (lt_add4_1_eq ((List.length_set ..).trans hqW4L) h4Le) hm4a fun m4b hm4b => ?_
    refine wp_submul_qd (i := i4Nat + 2)
      (by dsimp only [Arg.val, qj]; rw [bv64_2, bv64_8, hi4p2, bv64_mul8_ofNat_eq])
      (lt_add4_2_eq ((List.length_set ..).trans ((List.length_set ..).trans hqW4L)) h4Le) hm4b
      fun m4c hm4c => ?_
    refine wp_submul_qd (i := i4Nat + 3)
      (by dsimp only [Arg.val, qj]; rw [bv64_3, bv64_8, hi4p3, bv64_mul8_ofNat_eq])
      (lt_add4_3_eq ((List.length_set ..).trans
        ((List.length_set ..).trans ((List.length_set ..).trans hqW4L))) h4Le) hm4c
      fun m4d hm4d => ?_
    refine wp_step_addc_p2 (wp_step_add_jump ?_)
    have ⟨hq0Eq, hq1Eq, hq2Eq, hq3Eq⟩ := submul_drop4_elems hqW4L hqWin0Len h4Le hDrop4
    dsimp only [Arg.val, vals] at hm4d ⊢
    apply hRec4
    · dsimp only
      rw [show (4 : BitVec 64) = 4#64 from rfl, hi4p4ToNat, hi4ToNat]
      exact Nat.sub_lt_sub_left
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h4Le)
        (Nat.lt_add_of_pos_right (by decide : 0 < 4))
    · refine ⟨i4Nat + 4, _, h4Le, hi4p4,
        (List.length_set ..).trans ((List.length_set ..).trans
          ((List.length_set ..).trans ((List.length_set ..).trans hqW4L))),
        ?_, ?_, hm4d⟩
      · rw [(set4_take qWin4 i4Nat _ _ _ _ hQ4c).2]
        have h := congrArg (List.drop 4) hDrop4
        rw [List.drop_drop, List.drop_drop] at h; exact h
      · dsimp only [Arg.val, Val, p2AddcCarry, p2SubbBorrow] at hInv4 ⊢
        have hr4 := limbsVal_take_add4 rWin (i := i4Nat) hR4
        have hq04 := limbsVal_take_add4 qWin0 (i := i4Nat) hQ4
        have hstep4 := submul1_step4_nat
          (rWin[i4Nat]'(lt_add4_0 hR4)) (rWin[i4Nat + 1]'(lt_add4_1 hR4))
          (rWin[i4Nat + 2]'(lt_add4_2 hR4)) (rWin[i4Nat + 3]'(lt_add4_3 hR4))
          qh bw4
          (qWin0[i4Nat]'(lt_add4_0 hQ4)) (qWin0[i4Nat + 1]'(lt_add4_1 hQ4))
          (qWin0[i4Nat + 2]'(lt_add4_2 hQ4)) (qWin0[i4Nat + 3]'(lt_add4_3 hQ4))
        dsimp only at hstep4
        simp only [hq0Eq, hq1Eq, hq2Eq, hq3Eq]
        have hstep4' := congrArg (2 ^ (64 * i4Nat) * ·) hstep4
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_left_comm (2 ^ (64 * i4Nat)) qh.toNat] at hstep4'
        exact dm_submul_inv_step (step := 4) hInv4 hstep4'
          (set4_take qWin4 i4Nat _ _ _ _ hQ4c).1 hq04 hr4
  · -- Exit 4× loop; enter 1× tail loop
    have huleF : (BitVec.ofNat 64 i4Nat + 4#64).ule nb = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, hi4p4ToNat]; exact h4Le
    refine wp_step_cmp_jnz_f (by dsimp only [Arg.val, CmpOp.evalBits]; rw [bv64_4]; exact huleF) ?_
    -- 2. 1× tail `submul_1` loop: state = (borrow, i)
    refine rt_wp_loop_inv
      (fun (bi : Tup Val [i64, i64]) m1 =>
        ∃ (iNat : Nat) (qWin : List (BitVec 64)),
          iNat ≤ nb.toNat ∧ bi.2.1 = BitVec.ofNat 64 iNat ∧ qWin.length = nb.toNat ∧
          qWin.drop iNat = qWin0.drop iNat ∧
          limbsVal (qWin.take iNat) + qh.toNat * limbsVal (rWin.take iNat) =
            limbsVal (qWin0.take iNat) + 2 ^ (64 * iNat) * bi.1.toNat ∧
          (array64 qj qWin ⋆ (array64 r rWin ⋆ Rframe)) m1)
      (fun (bi : Tup Val [i64, i64]) _ => nb.toNat - bi.2.1.toNat)
      (fun J1 hJ1 => wp_step_jump (hJ1 (bw4, BitVec.ofNat 64 i4Nat, ()) m4
        ⟨i4Nat, qWin4, hi4Le, rfl, hqW4L, hDrop4, hInv4, hm4⟩))
      ?_
    intro J1 ⟨bw1, i1Bv, ⟨⟩⟩ m1 ⟨i1Nat, qWin1, hi1Le, hi1Eq, hqW1L, hDrop1, hInv1, hm1⟩ hRec1
    dsimp only [Blocks.get_here] at hi1Eq ⊢; subst i1Bv
    have hi1Lt64 : i1Nat < 2 ^ 64 := Nat.lt_of_le_of_lt hi1Le nb.isLt
    have hi1ToNat : (BitVec.ofNat 64 i1Nat).toNat = i1Nat := bv64_toNat_ofNat_lt hi1Lt64
    by_cases hi1Lt : i1Nat < nb.toNat
    · refine wp_step_cmp_jnz_t (dm_ult_true_bv hi1Lt) ?_
      have hi1LtR : i1Nat < rWin.length := dm_lt_of_eq hrWinLen hi1Lt
      have hi1LtQ : i1Nat < qWin1.length := dm_lt_of_eq hqW1L hi1Lt
      have hi1LtQ0 : i1Nat < qWin0.length := dm_lt_of_eq hqWin0Len hi1Lt
      have hi1p1Lt64 : i1Nat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hi1Lt nb.isLt
      refine wp_submul_r0 (i := i1Nat)
        (by dsimp only [Arg.val]; rw [bv64_8, bv64_mul8_ofNat_eq]) hi1LtR hm1 ?_
      refine wp_submul_q0 (i := i1Nat)
        (by dsimp only [Arg.val, qj]; rw [bv64_8, bv64_mul8_ofNat_eq]) hi1LtQ hm1
        fun m1' hm1' => ?_
      refine wp_step_addc_p2 (wp_step_addc_p2 (wp_step_add_jump ?_))
      have hi1p1 : BitVec.ofNat 64 i1Nat + 1#64 = BitVec.ofNat 64 (i1Nat + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
      have hq1Eq : qWin1[i1Nat]'hi1LtQ = qWin0[i1Nat]'hi1LtQ0 := by
        have h := congrArg (fun l => l[0]?) hDrop1
        rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem hi1LtQ, List.getElem?_eq_getElem hi1LtQ0] at h
        exact Option.some.inj h
      dsimp only [Arg.val, vals] at hm1' ⊢
      apply hRec1
      · dsimp only
        rw [bv64_1, hi1p1, bv64_toNat_ofNat_lt hi1p1Lt64, hi1ToNat]
        exact Nat.sub_lt_sub_left hi1Lt (Nat.lt_succ_self i1Nat)
      · refine ⟨i1Nat + 1, qWin1.set i1Nat _, hi1Lt, hi1p1, (List.length_set ..).trans hqW1L,
          ?_, ?_, hm1'⟩
        · rw [List.drop_set_of_lt (Nat.lt_succ_self i1Nat)]
          have h := congrArg (List.drop 1) hDrop1
          rw [List.drop_drop, List.drop_drop] at h; exact h
        · have hstep1 := submul1_step1_nat (rWin[i1Nat]'hi1LtR) qh bw1 (qWin0[i1Nat]'hi1LtQ0)
          dsimp only [Arg.val, Val, p2AddcCarry, p2SubbBorrow] at hInv1 hstep1 ⊢
          simp only [hq1Eq] at ⊢
          have hstep1' := congrArg (2 ^ (64 * i1Nat) * ·) hstep1
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
            ← Nat.mul_assoc (2 ^ (64 * i1Nat)) _ qh.toNat,
            Nat.mul_comm (2 ^ (64 * i1Nat) * _) qh.toNat] at hstep1'
          exact dm_submul_inv_step (step := 1) hInv1 hstep1'
            (limbsVal_take_succ_set hi1LtQ)
            (LimbGrind.limbsVal_take_succ (xs := qWin0) (k := i1Nat) hi1LtQ0)
            (LimbGrind.limbsVal_take_succ (xs := rWin) (k := i1Nat) hi1LtR)
    · have hi1EqNb : i1Nat = nb.toNat := Nat.le_antisymm hi1Le (Nat.le_of_not_lt hi1Lt)
      subst hi1EqNb
      refine wp_step_cmp_jnz_f (dm_ult_false_bv hi1Lt hi1Lt64) ?_
      have hSubEq :
          limbsVal qWin1 + qh.toNat * D = limbsVal qWin0 + 2 ^ (64 * nb.toNat) * bw1.toNat := by
        dsimp only at hInv1
        rw [List.take_of_length_le (Nat.le_of_eq hqW1L),
          List.take_of_length_le (Nat.le_of_eq hrWinLen),
          List.take_of_length_le (Nat.le_of_eq hqWin0Len)] at hInv1
        exact hInv1
      have hUnewLt : limbsVal qWin1 < 2 ^ (64 * nb.toNat) := hqW1L ▸ limbsVal_lt_pow qWin1
      -- 3. Conditional add-back join group (`qh_final`)
      let U := u_top.toNat * 2 ^ (64 * nb.toNat) + limbsVal qWin0
      refine LeanQbe.T.wp_join_group
        (fun (qhv : Tup Val [i64]) mA =>
          ∃ qFin : List (BitVec 64), qFin.length = nb.toNat ∧
            qhv.1.toNat = U / D ∧
            limbsVal qFin = U % D ∧ U % D < D ∧
            (array64 qj qFin ⋆ (array64 r rWin ⋆ Rframe)) mA)
        ?_ ?_
      · -- 4. Post-addback `if (j > 0)` join group -> jump to `Js`
        intro _ ⟨qhFin, ⟨⟩⟩ mA ⟨qFin, hqFinL, hqhFinEq, hqFinVal, hRemLt, hmA⟩
        have ⟨hqMidL, hqMidTk, hqMidWin, hqMidDr, hmMid⟩ :=
          submul_reassemble hjNbQ hnr hqFinL hmA
        generalize hqMidDef : qLo ++ qFin ++ qHi = qMid at hqMidL hqMidTk hqMidWin hqMidDr hmMid
        clear hqMidDef
        dsimp only [Blocks.get_here]
        refine LeanQbe.T.wp_join_group
          (fun (uq : Tup Val [i64, i64]) mF =>
            ∃ (qXs' : List (BitVec 64)) (hqLen' : qXs'.length = qXs.length),
              qXs'.take j.toNat = qXs.take j.toNat ∧
              qXs'.drop (j.toNat + nb.toNat) = qXs.drop (j.toNat + nb.toNat) ∧
              (0 < j.toNat →
                uq.2.1 = q_lo ∧
                (qXs'[j.toNat + nb.toNat - 1]'(dm_add_sub1_lt hjNbQ hnbGe2
                  (Nat.le_of_eq hqLen'.symm))).toNat = U / D ∧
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
          dsimp only [Blocks.get_here]
          exact wp_step_jump (hNext qXs' ut' ql' mF h1 h2 h3 h4 h5 hmF)
        · intro Jend hJend
          by_cases hjPos : 0 < j.toNat
          · have hgtT : (0#64 : BitVec 64).ult j = true := by
              rw [BitVec.ult, decide_eq_true_eq]; exact hjPos
            refine wp_step_cmp_jnz_t hgtT ?_
            have hjnb1Eq : j + nb - 1#64 = BitVec.ofNat 64 (j.toNat + nb.toNat - 1) :=
              bv64_add_sub_ofNat (dm_ge_of_ge2 hnbGe2) (Nat.lt_of_le_of_lt hjNbLe na.isLt)
            have hjnb1Lt : j.toNat + nb.toNat - 1 < qMid.length :=
              dm_add_sub1_lt hjNbQ hnbGe2 (Nat.le_of_eq hqMidL.symm)
            refine wp_step_add_i64 (wp_step_sub_i64 (wp_step_mul_add
              (wp_ld_q4 (i := j.toNat + nb.toNat - 1)
                (by dsimp only [Arg.val]; rw [bv64_1, bv64_8, hjnb1Eq, bv64_mul8_ofNat_eq])
                hjnb1Lt hmMid ?_)))
            refine wp_step_add_i64 (wp_step_sub_i64 (wp_step_mul_add
              (wp_st_q4 (i := j.toNat + nb.toNat - 1)
                (by dsimp only [Arg.val]; rw [bv64_1, bv64_8, hjnb1Eq, bv64_mul8_ofNat_eq])
                hjnb1Lt hmMid fun mF hmF => ?_)))
            refine wp_step_jump ?_
            dsimp only [Arg.val, vals] at hmF ⊢
            let qXs' := qMid.set (j.toNat + nb.toNat - 1) qhFin
            have ⟨htk', hdr', hremSplit⟩ :=
              submul_qmid_set_split (qhFin := qhFin) hnbGe2 hjNbQ
                hqMidL hqFinL hqMidTk hqMidWin hqMidDr hqFinVal
            refine hJend _ mF ⟨qXs', (List.length_set ..).trans hqMidL, htk', hdr',
              fun _ => ⟨rfl, by dsimp only [qXs']; rw [List.getElem_set_self, hqhFinEq],
                hremSplit, hRemLt⟩,
              fun h0 => absurd h0 (Nat.ne_of_gt hjPos), hmF⟩
          · have hj0 : j.toNat = 0 := Nat.eq_zero_of_not_pos hjPos
            have hgtF : (0#64 : BitVec 64).ult j = false := by
              rw [BitVec.ult, decide_eq_false_iff_not]; exact hjPos
            refine wp_step_cmp_jnz_f hgtF (wp_step_jump ?_)
            dsimp only [Arg.val, vals]
            have hqMidTkNb : qMid.take nb.toNat = qFin := by
              rw [hj0, List.drop_zero] at hqMidWin; exact hqMidWin
            exact hJend _ mA ⟨qMid, hqMidL, hqMidTk, hqMidDr,
              fun h => absurd hj0 (Nat.ne_of_gt h),
              fun _ => ⟨hqhFinEq, by rw [hqMidTkNb]; exact hqFinVal, hRemLt⟩, hmMid⟩
      · -- Entry of `if (borrow > u1)`
        intro Jadd hJadd
        by_cases hbwGt : u_top.ult bw1 = true
        · refine wp_step_cmp_jnz_t hbwGt ?_
          refine wp_step_sub_i64 ?_
          -- Pointer-walk `add_in_place` loop: state = (pd, pr, rem, c)
          refine rt_wp_loop_inv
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
                (array64 qj qAdd ⋆ (array64 r rWin ⋆ Rframe)) mP)
            (fun (st : Tup Val [i64, i64, i64, Ty.bool]) _ => st.2.2.1.toNat)
            (fun Jp hJp => wp_step_jump (hJp (qj, r, nb, false, ()) m1
              ⟨0, qWin1, Nat.zero_le _, by rw [Nat.mul_zero, BitVec.add_zero],
                by rw [Nat.mul_zero, BitVec.add_zero],
                by rw [Nat.sub_zero, bv64_ofNat_toNat],
                hqW1L, rfl,
                by simp only [List.take_zero, limbsVal_nil, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_mul, Nat.add_zero],
                hm1⟩))
            ?_
          intro Jp ⟨pd, pr, remBv, cBool, ⟨⟩⟩ mP
            ⟨kNat, qAdd, hkLe, hpdEq, hprEq, hremEq, hqAddL, hDropAdd, hInvAdd, hmP⟩ hRecP
          dsimp only [Blocks.get_here] at hpdEq hprEq hremEq ⊢
          subst pd; subst pr; subst remBv
          have hremLt64 : nb.toNat - kNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) nb.isLt
          have hremToNat : (BitVec.ofNat 64 (nb.toNat - kNat)).toNat = nb.toNat - kNat :=
            bv64_toNat_ofNat_lt hremLt64
          by_cases hkLt : kNat < nb.toNat
          · have hkLtQ : kNat < qAdd.length := dm_lt_of_eq hqAddL hkLt
            have hkLtQ1 : kNat < qWin1.length := dm_lt_of_eq hqW1L hkLt
            have hkLtR : kNat < rWin.length := dm_lt_of_eq hrWinLen hkLt
            have hkPos : 0 < nb.toNat - kNat := Nat.sub_pos_of_lt hkLt
            have hrem1Lt64 : nb.toNat - (kNat + 1) < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) nb.isLt
            have hgtT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (nb.toNat - kNat)) = true := by
              rw [BitVec.ult, decide_eq_true_eq, hremToNat]; exact hkPos
            refine wp_step_cmp_jnz_t hgtT ?_
            refine wp_ld_qw (i := kNat) rfl hkLtQ hmP ?_
            refine wp_ld_rw (i := kNat) rfl hkLtR hmP ?_
            refine wp_step_addc_p2 (wp_st_qw (i := kNat) rfl hkLtQ hmP fun mP' hmP' => ?_)
            refine wp_step_add_i64 (wp_step_add_i64 (wp_step_sub_i64 (wp_step_jump ?_)))
            have hsubRem : BitVec.ofNat 64 (nb.toNat - kNat) - 1#64 =
                BitVec.ofNat 64 (nb.toNat - (kNat + 1)) := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_ofNat_sub hkPos hremLt64, Nat.sub_sub]
            have hqAddElem : qAdd[kNat]'hkLtQ = qWin1[kNat]'hkLtQ1 := by
              have h := congrArg (fun l => l[0]?) hDropAdd
              rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
                List.getElem?_eq_getElem hkLtQ, List.getElem?_eq_getElem hkLtQ1] at h
              exact Option.some.inj h
            dsimp only [Arg.val, vals] at hmP' ⊢
            apply hRecP
            · dsimp only
              rw [bv64_1, hsubRem, bv64_toNat_ofNat_lt hrem1Lt64, hremToNat, Nat.sub_add_eq]
              exact Nat.sub_lt hkPos Nat.one_pos
            · refine ⟨kNat + 1, qAdd.set kNat _, hkLt,
                bv64_ptr_step8 qj kNat, bv64_ptr_step8 r kNat, hsubRem,
                (List.length_set ..).trans hqAddL, ?_, ?_, hmP'⟩
              · rw [List.drop_set_of_lt (Nat.lt_succ_self kNat)]
                have h := congrArg (List.drop 1) hDropAdd
                rw [List.drop_drop, List.drop_drop] at h; exact h
              · rw [limbsVal_take_succ_set hkLtQ,
                  LimbGrind.limbsVal_take_succ (xs := qWin1) (k := kNat) hkLtQ1,
                  LimbGrind.limbsVal_take_succ (xs := rWin) (k := kNat) hkLtR]
                dsimp only [Arg.val, Val] at hInvAdd ⊢
                rw [hqAddElem]
                exact addc_limbs_step hInvAdd
                  (bv64_addc_eq (qWin1[kNat]'hkLtQ1) (rWin[kNat]'hkLtR) cBool)
          · have hkEqNb : kNat = nb.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hkLt)
            subst hkEqNb
            have hgtF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (nb.toNat - nb.toNat)) = false := by
              rw [BitVec.ult, decide_eq_false_iff_not, hremToNat, Nat.sub_self]
              exact Nat.lt_irrefl 0
            refine wp_step_cmp_jnz_f hgtF (wp_step_jump ?_)
            dsimp only [Arg.val, vals]
            have hAddEq : limbsVal qAdd + (if cBool then 1 else 0) * 2 ^ (64 * nb.toNat) =
                limbsVal qWin1 + D := by
              dsimp only at hInvAdd
              rw [List.take_of_length_le (Nat.le_of_eq hqAddL),
                List.take_of_length_le (Nat.le_of_eq hqW1L),
                List.take_of_length_le (Nat.le_of_eq hrWinLen)] at hInvAdd
              exact hInvAdd
            have hUaddLt : limbsVal qAdd < 2 ^ (64 * nb.toNat) := hqAddL ▸ limbsVal_lt_pow qAdd
            have ⟨hq1Eq, hremEq, _⟩ :=
              (divmod_qstep_exact hDpos hDlt hUnewLt hUaddLt hqBounds hSubEq hAddEq).1 hbwGt
            exact hJadd _ mP ⟨qAdd, hqAddL, hq1Eq, hremEq, Nat.mod_lt U hDpos, hmP⟩
        · have hbwLe : u_top.ult bw1 = false := Bool.eq_false_iff.mpr hbwGt
          refine wp_step_cmp_jnz_f hbwLe (wp_step_jump ?_)
          dsimp only [Arg.val, vals]
          have ⟨hqEq, hremEq⟩ := submul_no_addback hDpos hDlt hUnewLt hqBounds hSubEq hbwLe
          exact hJadd _ m1 ⟨qWin1, hqW1L, hqEq, hremEq, Nat.mod_lt U hDpos, hm1⟩

/-! ## 5. Outer `j`-Loop (`divmodNb2JLoop_wp`) & Full `nb ≥ 2` Entry (`divmodNb2_wp`) -/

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
  by_cases h1 : rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) = true
  · refine wp_step_cmp_jnz_t h1 (wp_step_jump (hBody (by rw [h1, Bool.true_or])))
  · have h1F : rh.ult (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)) = false :=
      Bool.eq_false_iff.mpr h1
    refine wp_step_cmp_jnz_f h1F ?_
    by_cases h2 : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) = true
    · refine wp_step_cmp_jnz_t h2 ?_
      by_cases h3 : uNext.ult (qh * d0) = true
      · refine wp_step_cmp_jnz_t h3 (wp_step_jump
          (hBody (by rw [h1F, h2, h3]; rfl)))
      · have h3F : uNext.ult (qh * d0) = false := Bool.eq_false_iff.mpr h3
        refine wp_step_cmp_jnz_f h3F (hSkip (by rw [h1F, h2, h3F]; rfl))
    · have h2F : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64) == rh) = false :=
        Bool.eq_false_iff.mpr h2
      refine wp_step_cmp_jnz_f h2F (hSkip (by rw [h1F, h2F]; rfl))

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
    (hqhStore : (qXs'[j' + nb - 1]'(dm_add_sub1_lt
      (Nat.add_le_of_le_sub hnbLeNa (hj'Def.symm ▸ dm_pred_le_sub hjLe)) hnbGe2
      (hqLen'.symm ▸ hqL.symm ▸ hnq))).toNat = U / D)
    (hRemSplit : u_top'.toNat * 2 ^ (64 * (nb - 1)) +
      limbsVal ((qXs'.drop j').take (nb - 1)) = U % D)
    (hRemLt : U % D < D) :
    qXs'.take (j' - 1) = q1.take (j' - 1) ∧
    u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb) < 2 ^ 64 * D ∧
    aVal * 2 ^ s =
      (limbsVal ((qXs'.drop (j' + nb - 1)).take (na - nb + 1 - j')) * 2 ^ 64 * D +
        (u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb))) *
        2 ^ (64 * (j' - 1)) + limbsVal (q1.take (j' - 1)) := by
  have hnbGe1 : 1 ≤ nb := Nat.le_trans (by decide) hnbGe2
  have hj'LeSub : j' ≤ na - nb := hj'Def.symm ▸ dm_pred_le_sub hjLe
  have hj'NbLe : j' + nb ≤ na := Nat.add_le_of_le_sub hnbLeNa hj'LeSub
  have hj'LtNa : j' < na := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le
    (by decide : 0 < 2) hnbGe2)) hj'NbLe
  have hj'1Ltj' : j' - 1 < j' := Nat.sub_lt hj'Pos Nat.one_pos
  have hj'1LtQ1 : j' - 1 < q1.length := Nat.lt_trans hj'1Ltj' (Nat.lt_of_lt_of_le hj'LtNa hnq)
  have hqXs'Len : qXs'.length = q1.length := hqLen'.trans hqL
  have hTkPrev : qXs'.take (j' - 1) = q1.take (j' - 1) := by
    have h1 := congrArg (List.take (j' - 1)) hTk'
    have h2 := congrArg (List.take (j' - 1)) hqPreEq
    rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.sub_le j' 1)] at h1 h2
    exact h1.trans h2
  have hPrevElem : qXs'[j' - 1]'(hqXs'Len.symm ▸ hj'1LtQ1) = q1[j' - 1]'hj'1LtQ1 := by
    have h1 := congrArg (fun l => l[j' - 1]?) hTk'
    have h2 := congrArg (fun l => l[j' - 1]?) hqPreEq
    rw [List.getElem?_take_of_lt hj'1Ltj', List.getElem?_take_of_lt hj'1Ltj',
      List.getElem?_eq_getElem (hqXs'Len.symm ▸ hj'1LtQ1),
      List.getElem?_eq_getElem (hqL.symm ▸ hj'1LtQ1)] at h1
    rw [List.getElem?_take_of_lt hj'1Ltj', List.getElem?_take_of_lt hj'1Ltj',
      List.getElem?_eq_getElem (hqL.symm ▸ hj'1LtQ1),
      List.getElem?_eq_getElem hj'1LtQ1] at h2
    exact Option.some.inj (h1.trans h2)
  have hj'1NbLe : j' - 1 + nb ≤ qXs'.length :=
    Nat.le_trans (Nat.add_le_add_right (Nat.sub_le j' 1) nb)
      (Nat.le_trans hj'NbLe (hqXs'Len.symm ▸ hnq))
  have hUnextEq : u_top'.toNat * 2 ^ (64 * nb) + limbsVal ((qXs'.drop (j' - 1)).take nb) =
      (U % D) * 2 ^ 64 + (q1[j' - 1]'hj'1LtQ1).toNat := by
    have hsp := limbsVal_slice_split qXs' (j' - 1) 1 nb hnbGe1 hj'1NbLe
    rw [Nat.sub_add_cancel hj'Pos, Nat.mul_one] at hsp
    have h1 : limbsVal ((qXs'.drop (j' - 1)).take 1) = (q1[j' - 1]'hj'1LtQ1).toNat := by
      rw [limbsVal_take_one_eq
        (by rw [List.length_drop]; exact Nat.sub_pos_of_lt (hqXs'Len.symm ▸ hj'1LtQ1))]
      simp only [List.getElem_drop, Nat.add_zero, hPrevElem]
    rw [hsp, h1, dm_pow64_succ nb hnbGe1, ← hRemSplit, Nat.add_mul, Nat.mul_assoc u_top'.toNat,
      Nat.mul_comm (2 ^ 64) (limbsVal _)]
    ac_rfl
  have hUnextLt : u_top'.toNat * 2 ^ (64 * nb) +
      limbsVal ((qXs'.drop (j' - 1)).take nb) < 2 ^ 64 * D := by
    rw [hUnextEq]
    have hm : (U % D + 1) * 2 ^ 64 ≤ D * 2 ^ 64 := Nat.mul_le_mul_right _ hRemLt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (q1[j' - 1]'hj'1LtQ1).isLt _) hm
  have hQhiStep :
      limbsVal ((qXs'.drop (j' + nb - 1)).take (na - nb + 1 - j')) =
      U / D + 2 ^ 64 * limbsVal ((qCur.drop (jNat + nb - 1)).take (na - nb + 1 - jNat)) := by
    have h1Le : 1 ≤ na - nb + 1 - j' := Nat.le_sub_of_add_le' (Nat.add_le_add_right hj'LeSub 1)
    have hsumLe : j' + nb - 1 + (na - nb + 1 - j') ≤ qXs'.length := by
      have heq : j' + nb - 1 + (na - nb + 1 - j') = na := by
        rw [← Nat.sub_add_comm (dm_ge_of_ge2 hnbGe2),
          Nat.add_right_comm j' nb, Nat.add_sub_of_le (Nat.le_trans hj'LeSub (Nat.le_succ _)),
          Nat.add_right_comm (na - nb) 1 nb, Nat.sub_add_cancel hnbLeNa, Nat.add_sub_cancel]
      exact heq.symm ▸ hqXs'Len.symm ▸ hnq
    have hsp := limbsVal_slice_split qXs' (j' + nb - 1) 1 (na - nb + 1 - j') h1Le hsumLe
    have hj'nbEq : j' + nb = jNat + nb - 1 := by
      rw [hj'Def, Nat.sub_add_comm hjPos]
    have hDr'2 : qXs'.drop (j' + nb) = qCur.drop (jNat + nb - 1) := hj'nbEq ▸ hDr'
    have hcntSub : na - nb + 1 - j' - 1 = na - nb + 1 - jNat := by
      rw [Nat.sub_sub, hj'Def, Nat.sub_add_cancel hjPos]
    rw [Nat.sub_add_cancel (dm_ge_of_ge2 hnbGe2), hcntSub, Nat.mul_one, hDr'2] at hsp
    have h0 : limbsVal ((qXs'.drop (j' + nb - 1)).take 1) = U / D := by
      have htopLt := dm_add_sub1_lt hj'NbLe hnbGe2 (hqXs'Len.symm ▸ hnq)
      rw [limbsVal_take_one_eq (by rw [List.length_drop]; exact Nat.sub_pos_of_lt htopLt)]
      simp only [List.getElem_drop, Nat.add_zero]
      exact hqhStore
    rw [h0] at hsp; exact hsp
  refine ⟨hTkPrev, hUnextLt, ?_⟩
  have hdm : U / D * D + U % D = U := Nat.mul_comm D (U / D) ▸ Nat.div_add_mod U D
  have hq1Split := LimbGrind.limbsVal_take_succ (xs := q1) (k := j' - 1) hj'1LtQ1
  rw [Nat.sub_add_cancel hj'Pos] at hq1Split
  rw [hMainEq, hq1Split, hQhiStep, hUnextEq, dm_pow64_succ_l j' hj'Pos]
  conv => lhs; rw [← hdm]
  simp only [Nat.add_mul, ← Nat.mul_assoc]; ac_rfl

private theorem jloop_U_bounds2 {qCur : List (BitVec 64)} {u1 : BitVec 64} {j' nb : Nat}
    (hnbGe2 : 2 ≤ nb) (hjNb : j' + nb ≤ qCur.length) :
    let u0 := qCur[j' + nb - 1]'(dm_add_sub1_lt hjNb hnbGe2 (Nat.le_refl _))
    let uNext := qCur[j' + nb - 2]'(dm_add_sub2_lt hjNb hnbGe2 (Nat.le_refl _))
    let U := u1.toNat * 2 ^ (64 * nb) + limbsVal ((qCur.drop j').take nb)
    ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat) * 2 ^ (64 * (nb - 2)) ≤ U ∧
    U < ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat + 1) * 2 ^ (64 * (nb - 2)) := by
  dsimp only
  have hnbGe1 : 1 ≤ nb := Nat.le_trans (by decide) hnbGe2
  have hu0Lt : j' + nb - 1 < qCur.length := dm_add_sub1_lt hjNb hnbGe2 (Nat.le_refl _)
  have huNLt : j' + nb - 2 < qCur.length := dm_add_sub2_lt hjNb hnbGe2 (Nat.le_refl _)
  let u0 := qCur[j' + nb - 1]'hu0Lt
  let uNext := qCur[j' + nb - 2]'huNLt
  have hsp1 := limbsVal_slice_split qCur j' (nb - 1) nb (Nat.sub_le nb 1) hjNb
  have hsub1 : nb - (nb - 1) = 1 := Nat.sub_sub_self hnbGe1
  rw [hsub1] at hsp1
  have htop : limbsVal ((qCur.drop (j' + (nb - 1))).take 1) = u0.toNat := by
    have hlt : j' + (nb - 1) < qCur.length := Nat.add_sub_assoc hnbGe1 j' ▸ hu0Lt
    rw [limbsVal_take_one_eq (by rw [List.length_drop]; exact Nat.sub_pos_of_lt hlt)]
    simp only [List.getElem_drop, Nat.add_zero, u0, ← Nat.add_sub_assoc hnbGe1 j']
  have hsub2Le : nb - 2 ≤ nb - 1 := Nat.sub_le_sub_left (by decide : 1 ≤ 2) nb
  have hsp2 := limbsVal_slice_split qCur j' (nb - 2) (nb - 1) hsub2Le
    (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le nb 1) j') hjNb)
  have hsub2 : nb - 1 - (nb - 2) = 1 := by
    have h1 : 1 ≤ nb - 1 := Nat.le_sub_of_add_le (hnbGe2 : 1 + 1 ≤ nb)
    rw [← Nat.sub_sub nb 1 1]
    exact Nat.sub_sub_self h1
  rw [hsub2] at hsp2
  have hnxt : limbsVal ((qCur.drop (j' + (nb - 2))).take 1) = uNext.toNat := by
    have hlt : j' + (nb - 2) < qCur.length := Nat.add_sub_assoc hnbGe2 j' ▸ huNLt
    rw [limbsVal_take_one_eq (by rw [List.length_drop]; exact Nat.sub_pos_of_lt hlt)]
    simp only [List.getElem_drop, Nat.add_zero, uNext, ← Nat.add_sub_assoc hnbGe2 j']
  have hloLt : limbsVal ((qCur.drop j').take (nb - 2)) < 2 ^ (64 * (nb - 2)) := by
    have hlen : ((qCur.drop j').take (nb - 2)).length = nb - 2 :=
      List.length_take_of_le (by
        rw [List.length_drop]
        exact Nat.le_trans (Nat.sub_le nb 2) (Nat.le_sub_of_add_le' hjNb))
    have h := limbsVal_lt_pow ((qCur.drop j').take (nb - 2))
    rwa [hlen] at h
  rw [htop] at hsp1; rw [hnxt] at hsp2
  rw [hsp1, hsp2, dm_pow64_sub2 nb hnbGe2, dm_pow64_sub1_sub2 nb hnbGe2]
  let P := 2 ^ (64 * (nb - 2))
  let lo := limbsVal ((qCur.drop j').take (nb - 2))
  have hEqU :
      u1.toNat * (2 ^ 64 * 2 ^ 64 * P) + (lo + P * uNext.toNat + 2 ^ 64 * P * u0.toNat) =
      ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat) * P + lo := by
    simp only [Nat.add_mul, ← Nat.mul_assoc]
    have h1 : 2 ^ 64 * P * u0.toNat = u0.toNat * 2 ^ 64 * P := by
      rw [Nat.mul_comm (2 ^ 64 * P), ← Nat.mul_assoc]
    have h2 : P * uNext.toNat = uNext.toNat * P := Nat.mul_comm _ _
    rw [h1, h2]; ac_rfl
  change _ ≤ u1.toNat * (2 ^ 64 * 2 ^ 64 * P) + (lo + P * uNext.toNat + 2 ^ 64 * P * u0.toNat) ∧
    u1.toNat * (2 ^ 64 * 2 ^ 64 * P) + (lo + P * uNext.toNat + 2 ^ 64 * P * u0.toNat) < _
  rw [hEqU]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_mul _ 1 P, Nat.one_mul]
  exact Nat.add_lt_add_left hloLt _

private theorem divmodNb2JLoop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv u_top0 d0 j0 : BitVec 64}
    {aXs bXs q1 rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLeNa : nb.toNat ≤ na.toNat)
    (hsLt64 : s.toNat < 64)
    (hnq : na.toNat ≤ q1.length) (hnr : nb.toNat ≤ rXs.length)
    (hbPos : 0 < limbsVal (bXs.take nb.toNat))
    (hd1Ge : 2 ^ 63 ≤ d1.toNat)
    (hinv : inv21Spec d1 inv)
    (hD_eq : limbsVal (rXs.take nb.toNat) = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat)
    (hd1Top : rXs[nb.toNat - 1]'(dm_sub1_lt
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) hnbGe2) hnr) = d1)
    (hd0Sub : rXs[nb.toNat - 2]'(dm_sub2_lt hnbGe2 hnr) = d0)
    (huTopLt : u_top0.toNat * 2 ^ (64 * nb.toNat) +
        limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) <
      2 ^ 64 * limbsVal (rXs.take nb.toNat))
    (hNormA : u_top0.toNat * 2 ^ (64 * na.toNat) + limbsVal (q1.take na.toNat) =
      limbsVal (aXs.take na.toNat) * 2 ^ s.toNat)
    (hj0Eq : j0 = BitVec.ofNat 64 (na.toNat - nb.toNat + 1))
    (hnbMax : nb.toNat ≤ 2 ^ 61) (_hnaMax : na.toNat ≤ 2 ^ 61)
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
  have hnbGe1 : 1 ≤ nb.toNat := Nat.le_trans (by decide) hnbGe2
  have hnbPos : 0 < nb.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 2) hnbGe2
  have hDpos : 0 < D := by
    rw [show D = bVal * 2 ^ s.toNat from hD_eq]; exact Nat.mul_pos hbPos (Nat.two_pow_pos _)
  have hD_bounds1 : d1.toNat * 2 ^ (64 * (nb.toNat - 1)) ≤ D ∧
      D < (d1.toNat + 1) * 2 ^ (64 * (nb.toNat - 1)) := by
    have hsp := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 1) (dm_sub1_lt hnbPos hnr)
    rw [Nat.sub_add_cancel hnbGe1, hd1Top] at hsp
    have hloLt := limbsVal_take_lt_pow rXs (nb.toNat - 1)
    dsimp only [D]
    rw [hsp, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]
    exact ⟨Nat.le_add_left _ _, Nat.add_comm _ (d1.toNat * _) ▸ Nat.add_lt_add_right hloLt _⟩
  have hD_bounds2 : (d1.toNat * 2 ^ 64 + d0.toNat) * 2 ^ (64 * (nb.toNat - 2)) ≤ D ∧
      D < (d1.toNat * 2 ^ 64 + d0.toNat + 1) * 2 ^ (64 * (nb.toNat - 2)) := by
    have hsp1 := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 1) (dm_sub1_lt hnbPos hnr)
    rw [Nat.sub_add_cancel hnbGe1, hd1Top] at hsp1
    have hsp2 := limbsVal_take_succ (xs := rXs) (i := nb.toNat - 2) (dm_sub2_lt hnbGe2 hnr)
    have hsub21 : nb.toNat - 2 + 1 = nb.toNat - 1 := by
      rw [← Nat.sub_sub nb.toNat 1 1]
      exact Nat.sub_add_cancel (Nat.le_sub_of_add_le (hnbGe2 : 1 + 1 ≤ nb.toNat))
    rw [hsub21, hd0Sub] at hsp2
    have hloLt := limbsVal_take_lt_pow rXs (nb.toNat - 2)
    have hEqD : D = (d1.toNat * 2 ^ 64 + d0.toNat) * 2 ^ (64 * (nb.toNat - 2)) +
        limbsVal (rXs.take (nb.toNat - 2)) := by
      dsimp only [D]
      rw [hsp1, hsp2, dm_pow64_sub1_sub2 nb.toNat hnbGe2]
      simp only [Nat.add_mul]
      have hm1 : 2 ^ 64 * 2 ^ (64 * (nb.toNat - 2)) * d1.toNat =
          d1.toNat * 2 ^ 64 * 2 ^ (64 * (nb.toNat - 2)) := by
        rw [Nat.mul_comm (2 ^ 64 * _) d1.toNat, ← Nat.mul_assoc]
      have hm2 : 2 ^ (64 * (nb.toNat - 2)) * d0.toNat =
          d0.toNat * 2 ^ (64 * (nb.toNat - 2)) := Nat.mul_comm _ _
      rw [hm1, hm2]; ac_rfl
    rw [hEqD]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_mul (d1.toNat * 2 ^ 64 + d0.toNat) 1, Nat.one_mul]
    exact Nat.add_lt_add_left hloLt _
  unfold divmodNb2JLoopExpr
  -- Loop invariant on `(u_top, q_lo, j)`
  refine rt_wp_loop_inv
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
    (fun Jloop hJloop => wp_step_jump (hJloop (u_top0, 0#64, j0, ()) m
      ⟨na.toNat - nb.toNat + 1, q1, Nat.le_refl _, hj0Eq, rfl,
        fun _ => ⟨rfl, huTopLt, by
          simp only [Nat.sub_self, List.take_zero, limbsVal_nil, Nat.zero_mul, Nat.zero_add,
            Nat.add_sub_cancel]
          have hsp := limbsVal_slice_split q1 0 (na.toNat - nb.toNat) na.toNat
            (Nat.sub_le _ _) ((Nat.zero_add na.toNat).symm ▸ hnq)
          rw [List.drop_zero, Nat.zero_add, Nat.sub_sub_self hnbLeNa] at hsp
          have hpow :
              2 ^ (64 * na.toNat) = 2 ^ (64 * nb.toNat) * 2 ^ (64 * (na.toNat - nb.toNat)) := by
            rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le hnbLeNa]
          exact dm_jloop_init_arith hNormA hsp hpow⟩,
        fun h0 => absurd h0 (Nat.succ_ne_zero _), hm⟩))
    ?_
  intro Jloop ⟨u1, q_lo, jBv, ⟨⟩⟩ mJ ⟨jNat, qCur, hjLe, hjEq, hqL, hPosInv, hZeroInv, hmJ⟩ hRecJ
  dsimp only [Blocks.get_here] at hjEq ⊢; subst jBv
  have hjLt64 : jNat < 2 ^ 64 := dm_jloop_lt64 hnbGe2 hjLe na.isLt
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat := bv64_toNat_ofNat_lt hjLt64
  by_cases hjPos : 0 < jNat
  · have hgtT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 jNat) = true := by
      rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hjPos
    refine wp_step_cmp_jnz_t hgtT ?_
    let j' := jNat - 1
    have hj'Lt : j' < jNat := Nat.sub_lt hjPos Nat.one_pos
    have hj'Eq : BitVec.ofNat 64 jNat - 1#64 = BitVec.ofNat 64 j' := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_sub hjPos hjLt64]
    have hj'Lt64 : j' < 2 ^ 64 := Nat.lt_trans hj'Lt hjLt64
    have hj'ToNat : (BitVec.ofNat 64 j').toNat = j' := bv64_toNat_ofNat_lt hj'Lt64
    have hj'LeNaSub : j' ≤ na.toNat - nb.toNat := dm_pred_le_sub hjLe
    have hj'NbLe : j' + nb.toNat ≤ na.toNat := dm_jpred_add_le hnbLeNa hj'LeNaSub
    have hnaQCur : na.toNat ≤ qCur.length := hqL ▸ hnq
    have hj'NbLtQCur : j' + nb.toNat ≤ qCur.length := Nat.le_trans hj'NbLe hnaQCur
    have hj'Nb1Lt : j' + nb.toNat - 1 < qCur.length := dm_add_sub1_lt hj'NbLe hnbGe2 hnaQCur
    have hj'Nb2Lt : j' + nb.toNat - 2 < qCur.length := dm_add_sub2_lt hj'NbLe hnbGe2 hnaQCur
    have ⟨hqPreEq, hUltBD, hMainEq⟩ := hPosInv hjPos
    let U_lo := limbsVal ((qCur.drop j').take nb.toNat)
    let U := u1.toNat * 2 ^ (64 * nb.toNat) + U_lo
    dsimp only at hUltBD hMainEq
    change qCur.take j' = q1.take j' at hqPreEq
    change U < 2 ^ 64 * D at hUltBD
    change aVal * 2 ^ s.toNat =
      (limbsVal ((qCur.drop (jNat + nb.toNat - 1)).take (na.toNat - nb.toNat + 1 - jNat)) *
        2 ^ 64 * D + U) * 2 ^ (64 * j') + limbsVal (q1.take j') at hMainEq
    have hj'nb1Eq :
        BitVec.ofNat 64 jNat - 1#64 + nb - 1#64 = BitVec.ofNat 64 (j' + nb.toNat - 1) := by
      rw [hj'Eq]
      have hsub := bv64_add_sub_ofNat (x := BitVec.ofNat 64 j') (y := nb) (c := 1)
        (by rw [hj'ToNat]; exact dm_ge_of_ge2 hnbGe2)
        (by rw [hj'ToNat]; exact dm_add_lt_pow64 hj'NbLe na.isLt)
      rwa [hj'ToNat] at hsub
    refine wp_step_sub_i64 (wp_step_add_i64 (wp_step_sub_i64 (wp_step_mul_add
      (wp_ld_q4 (i := j' + nb.toNat - 1)
        (by dsimp only [Arg.val]; rw [bv64_1, bv64_8, hj'nb1Eq, bv64_mul8_ofNat_eq])
        hj'Nb1Lt hmJ ?_))))
    let u0 := qCur[j' + nb.toNat - 1]'hj'Nb1Lt
    -- Join group for trial quotient `qh`
    refine LeanQbe.T.wp_join_group
      (fun (qhv : Tup Val [i64]) mQ => mQ = mJ ∧ U / D ≤ qhv.1.toNat ∧ qhv.1.toNat ≤ U / D + 1)
      ?_ ?_
    · intro _ ⟨qh, ⟨⟩⟩ mQ ⟨hmQ, hqLb, hqUb⟩
      subst mQ; dsimp only [Blocks.get_here] at hqLb hqUb ⊢
      -- Handoff to `divmodNb2Submul_wp`!
      have hjNbLe' : (BitVec.ofNat 64 jNat - 1#64).toNat + nb.toNat ≤ na.toNat := by
        rw [hj'Eq, hj'ToNat]; exact hj'NbLe
      refine divmodNb2Submul_wp (Js := (Jloop, ())) (j_old := BitVec.ofNat 64 jNat)
        (j := BitVec.ofNat 64 jNat - 1#64)
        hnbGe2 hjNbLe' hnbMax hnaQCur hnr hDpos
        (by rw [hj'Eq, hj'ToNat]; exact ⟨hqLb, hqUb⟩) hmJ
        (fun qXs' u_top' q_lo' m' hqLen' hTk' hDr' hPos' hZero' hm' => ?_)
      simp only [hj'Eq, hj'ToNat] at hTk' hDr' hPos' hZero'
      apply hRecJ
      · dsimp only; rw [hj'Eq, hj'ToNat, hjToNat]; exact hj'Lt
      · refine ⟨j', qXs', Nat.le_succ_of_le hj'LeNaSub, hj'Eq, hqLen'.trans hqL, ?_, ?_, hm'⟩
        · intro hj'Pos
          have ⟨_, hqhStore, hRemSplit, hRemLt⟩ := hPos' hj'Pos
          change (qXs'[j' + nb.toNat - 1]'(hqLen'.symm ▸ hj'Nb1Lt)).toNat = U / D at hqhStore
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
          have hdm : U / D * D + U % D = U := by rw [Nat.mul_comm]; exact Nat.div_add_mod U D
          have hDr0 : qXs'.drop nb.toNat = qCur.drop nb.toNat := by
            rw [hj'0, Nat.zero_add] at hDr'; exact hDr'
          have hjNat1 : jNat = 1 := dm_eq_one_of_pred_zero hjPos hj'0
          rw [hjNat1, hj'0, Nat.add_comm 1 nb.toNat, Nat.add_sub_cancel,
            Nat.add_sub_cancel, Nat.mul_zero, Nat.pow_zero, limbsVal_take_zero] at hMainEq
          rw [hDr0, hRemEq]
          exact dm_jloop_zero_arith hMainEq hdm hqlEq
    · -- Trial quotient computation: `if (u1 >= d1)` vs `div21 + d0 check`
      intro Jqh hJqh
      by_cases hu1Ge : d1.ule u1 = true
      · refine wp_step_cmp_jnz_t hu1Ge (wp_step_jump ?_)
        dsimp only [Arg.val, vals]
        have hge : d1.toNat ≤ u1.toNat := by rwa [BitVec.ule, decide_eq_true_eq] at hu1Ge
        have hU_lo : u1.toNat * 2 ^ (64 * nb.toNat) ≤ U := Nat.le_add_right _ _
        have htb := trial_q_bounds_u1_ge hnbGe2 hd1Ge hD_bounds1.1 hD_bounds1.2 hU_lo hUltBD hge
        exact hJqh _ mJ ⟨rfl, htb.1, htb.2⟩
      · have hu1Lt : d1.ule u1 = false := Bool.eq_false_iff.mpr hu1Ge
        have hu1LtNat : u1.toNat < d1.toNat :=
          Nat.lt_of_not_le (by rwa [BitVec.ule, decide_eq_false_iff_not] at hu1Lt)
        refine wp_step_cmp_jnz_f hu1Lt (wp_step_umulw_64 ?_)
        dsimp only [Arg.val]
        refine div21_wp hd1Ge hu1LtNat hinv fun qh4_val r2_val hd21_eq hd21_lt => ?_
        have hd21 : qh4_val.toNat * d1.toNat + r2_val.toNat = u1.toNat * 2 ^ 64 + u0.toNat ∧
            r2_val.toNat < d1.toNat := ⟨hd21_eq, hd21_lt⟩
        have hj'nb2Eq : BitVec.ofNat 64 jNat - 1#64 + nb - 2#64 =
            BitVec.ofNat 64 (j' + nb.toNat - 2) := by
          rw [hj'Eq]
          have hsub := bv64_add_sub_ofNat (x := BitVec.ofNat 64 j') (y := nb) (c := 2)
            (by rw [hj'ToNat]; exact dm_ge2_of_ge2 hnbGe2)
            (by rw [hj'ToNat]; exact dm_add_lt_pow64 hj'NbLe na.isLt)
          rwa [hj'ToNat] at hsub
        refine wp_step_add_i64 (wp_step_sub_i64 (wp_step_mul_add
          (wp_ld_q4 (i := j' + nb.toNat - 2)
            (by dsimp only [Arg.val]; rw [bv64_1, bv64_2, bv64_8, hj'nb2Eq, bv64_mul8_ofNat_eq])
            hj'Nb2Lt hmJ ?_)))
        let uNext := qCur[j' + nb.toNat - 2]'hj'Nb2Lt
        have hU_bounds2 := jloop_U_bounds2 (qCur := qCur) (u1 := u1) (j' := j')
          (nb := nb.toNat) hnbGe2 hj'NbLtQCur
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
        refine wp_step_umulw_64 ?_
        -- Outer `if (cond1)` join group (`qh, p_lo, p_hi`) -> jumps to `Jqh`
        refine LeanQbe.T.wp_join_group
          (fun (qv : Tup Val [i64, i64, i64]) m3 => m3 = mJ ∧ qv.1 = qhFin)
          ?_ ?_
        · intro _ ⟨qf, _, _, ⟨⟩⟩ m3 ⟨hm3, hqf⟩
          subst m3; dsimp only [Blocks.get_here] at hqf ⊢; subst qf
          exact wp_step_jump (hJqh (qhFin, ()) mJ ⟨rfl, htrial.1, htrial.2⟩)
        · intro Jc1Out hJc1Out
          refine LeanQbe.T.wp_join_group
            (fun (_ : Tup Val []) m3 => m3 = mJ ∧ cond1 = true)
            ?_ ?_
          · intro _ ⟨⟩ m3 ⟨hm3, hc1T⟩
            subst m3; dsimp only [Blocks.get_here]
            refine wp_step_sub_i64 (wp_step_add_i64 ?_)
            refine LeanQbe.T.wp_join_group
              (fun (qv1 : Tup Val [i64, i64, i64]) m3' => m3' = mJ ∧ qv1.1 = qhFin)
              ?_ ?_
            · intro _ ⟨qf1, pl1, ph1, ⟨⟩⟩ m3' ⟨hm3', hqf1⟩
              subst m3'; dsimp only [Blocks.get_here] at hqf1 ⊢; subst qf1
              exact wp_step_jump (hJc1Out (qhFin, pl1, ph1, ()) mJ ⟨rfl, rfl⟩)
            · intro JwrapOut hJwrapOut
              by_cases hwrap : d1.ule rh2 = true
              · refine wp_step_cmp_jnz_t hwrap (wp_step_umulw_64 ?_)
                refine LeanQbe.T.wp_join_group
                  (fun (qv2 : Tup Val [i64]) m4 => m4 = mJ ∧ qv2.1 = qhFin)
                  ?_ ?_
                · intro _ ⟨qf2, ⟨⟩⟩ m4 ⟨hm4, hqf2⟩
                  subst m4; dsimp only [Blocks.get_here] at hqf2 ⊢; subst qf2
                  exact wp_step_jump (hJwrapOut (qhFin, qh1' * d0,
                    BitVec.ofNat 64 (qh1'.toNat * d0.toNat / 2 ^ 64), ())
                    mJ ⟨rfl, rfl⟩)
                · intro Jc2Out hJc2Out
                  refine LeanQbe.T.wp_join_group
                    (fun (_ : Tup Val []) m4 => m4 = mJ ∧ cond2 = true)
                    ?_ ?_
                  · intro _ ⟨⟩ m4 ⟨hm4, hc2T⟩
                    subst m4; dsimp only [Blocks.get_here]
                    refine wp_step_sub_i64 (wp_step_jump ?_)
                    dsimp only [Arg.val, vals]
                    refine hJc2Out _ mJ ⟨rfl, ?_⟩
                    simp only [qhFin, hc1T, hwrap, hc2T, ↓reduceIte, qh1', bv64_1]
                  · intro Jc2Body hJc2Body
                    refine divmod_d0_cond_step (Jbody := Jc2Body)
                      (fun hc2T => hJc2Body () mJ ⟨rfl, hc2T⟩)
                      (fun hc2F => wp_step_jump (hJc2Out (qh1', ()) mJ ⟨rfl, by
                        dsimp only [Arg.val] at hc2F
                        rw [bv64_1] at hc2F
                        simp only [qhFin, cond2, rh2, qh1', uNext, hc1T, hwrap, hc2F,
                          Bool.false_eq_true, ↓reduceIte]⟩))
              · have hwrapF : d1.ule rh2 = false := Bool.eq_false_iff.mpr hwrap
                refine wp_step_cmp_jnz_f hwrapF (wp_step_jump ?_)
                dsimp only [Arg.val, vals]
                refine hJwrapOut _ mJ ⟨rfl, ?_⟩
                simp only [qhFin, hc1T, hwrapF, Bool.false_eq_true, ↓reduceIte, qh1', bv64_1]
          · intro Jc1Body hJc1Body
            refine divmod_d0_cond_step (Jbody := Jc1Body)
              (fun hc1T => hJc1Body () mJ ⟨rfl, hc1T⟩)
              (fun hc1F => wp_step_jump (hJc1Out (qh4_val, qh4_val * d0,
                BitVec.ofNat 64 (qh4_val.toNat * d0.toNat / 2 ^ 64), ())
                mJ ⟨rfl, by
                  dsimp only [Arg.val] at hc1F
                  simp only [qhFin, cond1, uNext, hc1F, Bool.false_eq_true, ↓reduceIte]⟩))
  · -- Exit `j` loop (`jNat = 0`): handoff to `divmodNb2Tail_wp`!
    have hj0 : jNat = 0 := Nat.eq_zero_of_not_pos hjPos
    subst hj0
    have hgtF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false := by decide
    refine wp_step_cmp_jnz_f hgtF ?_
    have ⟨hrLtD, hFinEq⟩ := hZeroInv rfl
    dsimp only [D] at hrLtD hFinEq
    rw [hD_eq] at hrLtD hFinEq
    exact divmodNb2Tail_wp (u_top := u1) (j := BitVec.ofNat 64 0)
      hnbGe2 hnbLeNa hsLt64 (hqL ▸ hnq) hnr hbPos hrLtD hFinEq hmJ
      (fun q' r' m' h1 h2 => hQ q' r' m' (h1.trans hqL) h2)

public theorem divmodNb2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {a na b nb q r s d1 inv : BitVec 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLeNa : nb.toNat ≤ na.toNat)
    (hsLt64 : s.toNat < 64)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnq : na.toNat ≤ qXs.length) (hnr : nb.toNat ≤ rXs.length)
    (hnbMax : nb.toNat ≤ 2 ^ 61) (hnaMax : na.toNat ≤ 2 ^ 61)
    (hbLastElem : bXs[nb.toNat - 1]'(Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hnbGe2) Nat.one_pos) hnb) ≠ 0#64)
    (hsClz : s = (bXs[nb.toNat - 1]'(Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hnbGe2) Nat.one_pos) hnb)).clz)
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
  have hnbGe1 : 1 ≤ nb.toNat := Nat.le_trans (by decide) hnbGe2
  have hnbPos : 0 < nb.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 2) hnbGe2
  have hclz := clz64_bounds_of_ne_zero hbLastElem
  have hbNormLt : bVal * 2 ^ s.toNat < 2 ^ (64 * nb.toNat) := by
    have hsp := limbsVal_take_succ (xs := bXs) (i := nb.toNat - 1) (dm_sub1_lt hnbPos hnb)
    rw [Nat.sub_add_cancel hnbGe1] at hsp
    have hloLt := limbsVal_take_lt_pow bXs (nb.toNat - 1)
    have htopLt : (bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat * 2 ^ s.toNat < 2 ^ 64 := by
      rw [hsClz]; exact hclz.2.2
    have htopNext : ((bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat + 1) * 2 ^ s.toNat ≤
        2 ^ 64 := by
      have hdiv : (bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat < 2 ^ (64 - s.toNat) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s.toNat)
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hsLt64)]; exact htopLt
      have hm := Nat.mul_le_mul_right (2 ^ s.toNat) hdiv
      rwa [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hsLt64)] at hm
    have hbLt : bVal < ((bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat + 1) *
        2 ^ (64 * (nb.toNat - 1)) := by
      dsimp only [bVal]
      rw [hsp, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1))),
        Nat.add_comm (limbsVal _)]
      exact Nat.add_lt_add_left hloLt _
    have hm3 : bVal * 2 ^ s.toNat < ((bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat + 1) *
        2 ^ (64 * (nb.toNat - 1)) * 2 ^ s.toNat :=
      Nat.mul_lt_mul_of_pos_right hbLt (Nat.two_pow_pos _)
    have hm4 :
        ((bXs[nb.toNat - 1]'(dm_sub1_lt hnbPos hnb)).toNat + 1) *
          2 ^ (64 * (nb.toNat - 1)) * 2 ^ s.toNat ≤
        2 ^ (64 * nb.toNat) := by
      rw [Nat.mul_right_comm, dm_pow64_succ nb.toNat hnbGe1,
        Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]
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
    dsimp only [Blocks.get_here]
    have hnb2Eq : nb - 2#64 = BitVec.ofNat 64 (nb.toNat - 2) := bv64_sub_ofNat hnbGe2
    have hnb2LtR1 : nb.toNat - 2 < r1.length := hr1L.symm ▸ dm_sub2_lt hnbGe2 hnr
    have hnb1LtR1 : nb.toNat - 1 < r1.length := hr1L.symm ▸ dm_sub1_lt hnbPos hnr
    refine wp_step_sub_i64 (wp_step_mul_add (wp_ld_r4 (i := nb.toNat - 2)
      (by dsimp only [Arg.val]; rw [bv64_2, bv64_8, hnb2Eq, bv64_mul8_ofNat_eq])
      hnb2LtR1 hmN ?_))
    refine wp_step_sub_i64 (wp_step_add_i64 ?_)
    have hd1Top : r1[nb.toNat - 1]'hnb1LtR1 = d1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hd1Val, ← hNormB]
      have hsp := limbsVal_take_succ (xs := r1) (i := nb.toNat - 1) hnb1LtR1
      rw [Nat.sub_add_cancel hnbGe1] at hsp
      have hloLt := limbsVal_take_lt_pow r1 (nb.toNat - 1)
      rw [hsp, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1))),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hloLt, Nat.zero_add]
    have huTopLt : u_top0.toNat * 2 ^ (64 * nb.toNat) +
        limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) <
      2 ^ 64 * limbsVal (r1.take nb.toNat) := by
      have hpowS : 2 ^ s.toNat ≤ 2 ^ 63 :=
        Nat.pow_le_pow_right (by decide) (Nat.le_pred_of_lt hsLt64)
      dsimp only at huTopLtS
      have huLtD1 : u_top0.toNat + 1 ≤ d1.toNat :=
        Nat.succ_le_of_lt (Nat.lt_of_lt_of_le huTopLtS (Nat.le_trans hpowS hd1Ge))
      have hDge : d1.toNat * 2 ^ (64 * (nb.toNat - 1)) ≤ limbsVal (r1.take nb.toNat) := by
        have hsp := limbsVal_take_succ (xs := r1) (i := nb.toNat - 1) hnb1LtR1
        rw [Nat.sub_add_cancel hnbGe1, hd1Top] at hsp
        rw [hsp, Nat.mul_comm (2 ^ (64 * (nb.toNat - 1)))]; exact Nat.le_add_left _ _
      have hremLt :
          limbsVal ((q1.drop (na.toNat - nb.toNat)).take nb.toNat) < 2 ^ (64 * nb.toNat) := by
        have hlen : ((q1.drop (na.toNat - nb.toNat)).take nb.toNat).length = nb.toNat :=
          List.length_take_of_le (by
            rw [List.length_drop, hq1L]
            exact Nat.le_sub_of_add_le' ((Nat.sub_add_cancel hnbLeNa).symm ▸ hnq))
        have h := limbsVal_lt_pow ((q1.drop (na.toNat - nb.toNat)).take nb.toNat)
        rwa [hlen] at h
      have h1 :
          (u_top0.toNat + 1) * 2 ^ (64 * nb.toNat) ≤ 2 ^ 64 * limbsVal (r1.take nb.toNat) := by
        rw [dm_pow64_succ_l nb.toNat hnbGe1, ← Nat.mul_assoc, Nat.mul_comm (u_top0.toNat + 1),
          Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ huLtD1) hDge)
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hremLt _) h1
    have hj0Eq : na - nb + 1#64 = BitVec.ofNat 64 (na.toNat - nb.toNat + 1) := by
      have hsub : na - nb = BitVec.ofNat 64 (na.toNat - nb.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnbLeNa), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt)]
      rw [hsub, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
    exact divmodNb2JLoop_wp hnbGe2 hnbLeNa hsLt64 (hq1L.symm ▸ hnq) (hr1L.symm ▸ hnr)
      hbPos hd1Ge hinv hNormB hd1Top rfl huTopLt hNormA hj0Eq hnbMax hnaMax hmN
      (fun q' r' m' h1 h2 => hQ q' r' m' (h1.trans hq1L) (h2.trans hr1L))
  · -- Normalization entry: `if (s == 0)` copy `a->q`, `b->r`, else `shl` `a->q`, `b->r`
    intro Jn hJn
    by_cases hs0 : s = 0#64
    · refine wp_step_cmp_jnz_t (by dsimp only [Arg.val, CmpOp.evalBits]; rw [hs0]; rfl) ?_
      refine divmod_copy_loop_wp (sep4_pull_aq .. ▸ hm) hna hnq fun qCur mI hqL hqVal hmI => ?_
      have hmI4 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mI :=
        (sep4_pull_aq ..).symm ▸ hmI
      refine divmod_copy_loop_wp (sep4_pull_br .. ▸ hmI4) hnb hnr fun rCur mK hrL hrVal hmK => ?_
      have hmK4 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur ⋆ R) mK :=
        (sep4_pull_br ..).symm ▸ hmK
      refine wp_step_jump (hJn (0#64, ()) mK ⟨qCur, rCur, hqL, hrL,
        by simp only [hs0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
          Nat.pow_zero, Nat.mul_one, aVal, hqVal],
        by simp only [hs0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.pow_zero, Nat.mul_one,
          bVal, hrVal],
        by rw [hs0, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.two_pow_pos _,
        hmK4⟩)
    · refine wp_step_cmp_jnz_f
        (by dsimp only [Arg.val, CmpOp.evalBits]; exact beq_false_of_ne hs0) ?_
      have hsPos : 0 < s.toNat := bv64_toNat_pos_of_ne hs0
      refine wp_step_sub_i64 ?_
      refine divmod_shl_loop_wp (sep4_pull_aq .. ▸ hm) hsPos hsLt64 hna hnq
        fun pA qCur mI hqL hcyLt hqVal hmI => ?_
      have hmI4 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rXs ⋆ R) mI :=
        (sep4_pull_aq ..).symm ▸ hmI
      refine divmod_shl_loop_wp (sep4_pull_br .. ▸ hmI4) hsPos hsLt64 hnb hnr
        fun pB rCur mK hrL hcyBLt hrVal hmK => ?_
      have hmK4 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qCur ⋆ array64 r rCur ⋆ R) mK :=
        (sep4_pull_br ..).symm ▸ hmK
      refine wp_step_jump (hJn (pA.fst, ()) mK
        ⟨qCur, rCur, hqL, hrL, ?_, drop_high_carry_r hrVal hbNormLt, hcyLt, hmK4⟩)
      rw [Nat.mul_comm pA.fst.toNat, Nat.add_comm]; exact hqVal

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
