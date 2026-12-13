/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.LimbGrind
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas

/-!
# `GrindCheckers.Common.ProofPrelude`: Unified FrameCalc V2 + `C0Grind` + `StateLens` Prelude

Single private import for `GrindCheckers` WP proof modules, bundling `FrameCalc`, `Std.C0`,
`C0Stepper`, `Std.{Index64, BytesU32, SliceCarve}`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp,
StateLens}`, `C0Grind`, `LimbGrind`, `ProofKit`, head-only WP steppers, word-offset address and
`List.set`/`BitVec` comparison helpers, and reflective `O(N)` `sep2..sep5` positional pullers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std.ExtHashMap LeanQbe.T

public section

/-- Two-arm `wp_join` specialized to tuple-packed continuations `Tup Cont [ts]`. -/
theorem gc_wp_join_tup {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val ts → Expr Val Cont rs) (entry : Tup Cont [ts] → Expr Val Cont rs)
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (xs : Tup Val ts) (m : Mem 64), P xs m → wp Γ Q X (body xs) m)
    (hentry : ∀ (Js : Tup Cont [ts]),
      (∀ (xs : Tup Val ts) (m : Mem 64), P xs m → Js.fst xs m) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  LeanQbe.T.wp_join body (fun J => entry (J, ())) P hbody (fun J h => hentry (J, ()) h)

/-- One-line tactic applying `gc_wp_join_tup` with postcondition predicate `p`. -/
macro "fjoin_tup " p:term : tactic =>
  `(tactic| refine LeanQbe.T.Examples.GrindCheckers.Common.gc_wp_join_tup _ _ $p ?_ ?_)

theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem bv64_and_mask_le (x m : BitVec 64) : (x &&& m).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem bv64_and_le (x m : BitVec 64) : (x &&& m).toNat ≤ m.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7#64 = 0#64) : x.toNat % 8 = 0 := by
  have h1 : (x &&& 7#64).toNat = 0 := congrArg BitVec.toNat h
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 3)] at h1
  exact h1

theorem toNat_mod4_of_and3 (x : BitVec 64) (h : x &&& 3#64 = 0#64) : x.toNat % 4 = 0 := by
  have h1 : (x &&& 3#64).toNat = 0 := congrArg BitVec.toNat h
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 2)] at h1
  exact h1

/-! ## 1. Shared Head-Only WP Steppers -/

theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_xor_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ^^^ b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i64) (a, b, ())) k) m := by
  rw [wp_let_xor_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_ashr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.sshiftRight (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ashr i64) (a, b, ())) k) m := by
  rw [wp_let_ashr_eq]; dsimp only [lift2, i64]; exact hk

theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

theorem wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_mul_add hk)

theorem wp_add2_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (e.val + (a.val + b.val + c.val) * d.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, d, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (e, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_add_i64 (wp_mul_add hk))

theorem wp_add_sub_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b s c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val - s.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, s, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, c, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (d, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_sub_i64 (wp_mul_add hk))

theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

theorem wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

theorem wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

theorem wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

theorem wp_load_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : wp Γ Q X (cont xs[idx]!) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm ?_
  rwa [getElem!_pos xs idx hi] at hc

theorem wp_store_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : ∀ m', (array64 arrBase (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store v (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  exact wp_store_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm hc

theorem wp_load_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := i) ?_ hi hm hk
  dsimp only [Arg.val]; congr 1; rw [BitVec.mul_comm, BitVec.ofNat_mul]

theorem wp_store_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base v : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 base (xs.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store (Arg.var v) (Arg.var p2.fst) k) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := i) ?_ hi hm hk
  dsimp only [Arg.val]; congr 1; rw [BitVec.mul_comm, BitVec.ofNat_mul]

theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {hint : InlineHint} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ hS, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem call_step_vs {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X)
    (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Shared Word-Offset Address, `List.set`, & `BitVec` Comparison Helpers -/

theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

theorem addr_mul8_var (p x : BitVec 64) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  addr_mul8 p x x.toNat rfl

theorem addr_add_mul8 (p a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    p + (a + b) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat)) :=
  addr_mul8 p (a + b) _ (bv64_add_toNat a b h)

private theorem bv64_add3_toNat_eq (a b c : BitVec 64)
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b (by omega)
  rw [bv64_add_toNat (a + b) c (by omega), hab]

theorem addr_add2_mul8 (p a b c : BitVec 64)
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    p + (a + b + c) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat + c.toNat)) :=
  addr_mul8 p (a + b + c) _ (bv64_add3_toNat_eq a b c h)

theorem addr_slot_sub (p : BitVec 64) (c k : Nat) (sp : BitVec 64)
    (hc : k ≤ c) (hcHi : c ≤ 256) (hspLo : k ≤ sp.toNat) (hspHi : sp.toNat ≤ 64) :
    p + (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8 =
      p + BitVec.ofNat 64 (8 * (c + (sp.toNat - k))) := by
  have h1 : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcHi (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hcHi hspHi) (by decide))]
  have h2 : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hc hcHi) (by decide))]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, hkNat]; omega)), h1, hkNat]
    omega
  exact addr_mul8 p _ _ h2

theorem len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

theorem set_lt {α : Type} {l : List α} {i k : Nat} {v : α}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

theorem idx_add_lt {x n u len i : Nat}
    (hx : x + n ≤ u) (hi : i < n) (hl : len = u) : x + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi x) hx

theorem le_of_add_le_left {a b u : Nat} (h : a + b ≤ u) : a ≤ u :=
  Nat.le_trans (Nat.le_add_right a b) h

theorem le_of_le_of_eq {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

theorem eq_of_lt_succ_not_lt {u i : Nat} (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

theorem hdr2048_lt {h : List (BitVec 64)} (hl : h.length = 2048) {i : Nat}
    (hi : i < 2048) : i < h.length :=
  hl ▸ hi

theorem add_ne_of_lt {a b s : Nat} (h : a < b) : b + s ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right b s))

theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

theorem le_of_ule_true {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; exact decide_eq_true_eq.mp h

theorem lt_of_ult32_true {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat :=
  decide_eq_true_eq.mp h

theorem le_of_ult32_false {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

theorem bv64_mod2_eq1 {x : BitVec 64} (h : x &&& 1#64 ≠ 0#64) : x.toNat % 2 = 1 := by
  have h1 : (x &&& 1#64).toNat ≠ 0 := fun he => h (BitVec.eq_of_toNat_eq he)
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 1)] at h1
  have hlt : x.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem bv64_mod2_eq0 {x : BitVec 64} (h : x &&& 1#64 = 0#64) : x.toNat % 2 = 0 := by
  have h1 : (x &&& 1#64).toNat = 0 := congrArg BitVec.toNat h
  rwa [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 1)] at h1

theorem bv64_toNat_le100 {n : Nat} (h : n ≤ 100) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))]

theorem le100_of_le48 {n : Nat} (h : n ≤ 48) : n ≤ 100 :=
  Nat.le_trans h (by decide)

theorem nat_lt_pow60_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 60 :=
  Nat.lt_trans h (by decide)

theorem lt_6_4_add_of_le {n k : Nat} {ps : List (BitVec 32)}
    (hk : k < n) (h4n : 6 + 4 * n ≤ ps.length) (j : Nat) (hj : j ≤ 3) :
    6 + 4 * k + j < ps.length := by
  omega

theorem i32_bytes_le_pow64 : i32.bytes ≤ 2 ^ 64 := by decide

theorem load32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {P : BitVec 32 → Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i32 p = some v ∧ P v := by
  have h := loadVal_array (t := i32) i32_bytes_le_pow64 hi hm
  change loadVal m i32 (a + BitVec.ofNat 64 (4 * i)) = some xs[i] at h
  exact ⟨xs[i], heq ▸ h, hk⟩

/-! ## 3. Shared Reflective `O(N)` `sep2..sep5` Positional Pullers -/

theorem sep2_1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := by fperm h

theorem sep2_1_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := by fperm h

theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := by fperm h

theorem sep2_2_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := by fperm h

theorem sep3_1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ R)) m := by fperm h

theorem sep3_1_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by fperm h

theorem sep3_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := by fperm h

theorem sep3_2_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by fperm h

theorem sep3_3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := by fperm h

theorem sep3_3_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by fperm h

theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := by fperm h

theorem sep4_1_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h

theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := by fperm h

theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h

theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := by fperm h

theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h

theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := by fperm h

theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h

theorem sep5_1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := by fperm h

theorem sep5_1_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by fperm h

theorem sep5_2 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m := by fperm h

theorem sep5_3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := by fperm h

theorem sep5_4 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m := by fperm h

theorem sep5_5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := by fperm h

end

end LeanQbe.T.Examples.GrindCheckers.Common
