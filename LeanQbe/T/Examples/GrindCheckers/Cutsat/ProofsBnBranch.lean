/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 WP Proofs: `lia_branch_bn` & `lia_unsat_bn` (`GrindCheckers.Cutsat.ProofsBnBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, axiom-free, `set_option framecalc.check true`)
for Mode 1 (`LcnfC0BigNum`) branch-and-bound split and refutation/pop rules:
- `lia_branch_bn_wp` (`OP_BRANCH`, `liaBranchBnSpec`)
- `lia_unsat_bn_wp_of_bstack_lt` (`OP_UNSAT`, ready to wrap `liaUnsatBnSpec` once `Spec.lean:734`
  strengthens `savedN < maxFacts` to `savedN < nFacts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers, `Expr` Shorthands & Shared Signed-Slot Copy Combinator -/

private noncomputable abbrev op2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : BitVec 64 × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } k
private noncomputable abbrev cmp2 (o : CmpOp) (a b : Arg Val i64)
    (k : Bool × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 Ty.bool rfl, args := (a, b, ()) } k
private noncomputable abbrev idxPtr (arr idx : Arg Val i64)
    (k : BitVec 64 × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  op2 (OpCode.mul i64) idx (Arg.imm 8) fun a => op2 (OpCode.add i64) arr (Arg.var a.fst) k
private noncomputable abbrev ldIdx (arr idx : Arg Val i64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := idxPtr arr idx fun p => Expr.load i64 (Arg.var p.fst) k
private noncomputable abbrev stIdx
    (arr idx val : Arg Val i64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  idxPtr arr idx fun p => Expr.store (t := i64) val (Arg.var p.fst) k
private noncomputable abbrev failIf (o : CmpOp) (a b : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cmp2 o a b fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm (t := i64) 0, ())) k
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m :=
  h a rfl
private c0_subexpr_slice! brPrologueSlice from lia_branch_bn_body at []
  cut [kZero at [to_loop]]
private c0_subexpr! brAfterPrologueSub from lia_branch_bn_body at [to_loop]
private c0_subexpr_slice! brZeroLoopSlice from brAfterPrologueSub at []
  cut [exitExpr at [body 0, to_jnz, jnzF]]
private c0_subexpr! brAfterZeroSub from brAfterPrologueSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! brTermLoopSlice from brAfterZeroSub at []
  cut [exitExpr at [body 0, to_jnz, jnzF]]
private c0_subexpr! brPushAndFinishSub from brAfterZeroSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! brPushHdrSlice from brPushAndFinishSub at []
  cut [exitExpr at [to_loop]]
private c0_subexpr_slice! brNegLoopSlice from brPushAndFinishSub at [to_loop]
  cut [exitExpr at [body 0, to_jnz, jnzF]]
private c0_subexpr_slice! unPrologueSlice from lia_unsat_bn_body at []
  cut [kZero at [to_loop]]
private c0_subexpr! unAfterPrologueSub from lia_unsat_bn_body at [to_loop]
private c0_subexpr_slice! unZeroLoopSlice from unAfterPrologueSub at []
  cut [exitExpr at [body 0, to_jnz, jnzF]]
private c0_subexpr! unAfterZeroSub from unAfterPrologueSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! unAfterZeroSlice from unAfterZeroSub at []
  cut [kContra at [to_group, entry], kPop at [to_group, body 0, to_jnz, jnzF, to_load]]
private c0_subexpr! unContraSub from unAfterZeroSub at [to_group, entry]
private c0_subexpr! unPopLoadSub from unAfterZeroSub at [to_group, body 0, to_jnz, jnzF, to_load]
private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem bv64_mul8_eq (idx : BitVec 64) :
    idx * (8 : BitVec 64) = BitVec.ofNat 64 (8 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
private theorem bv64_add_k_mul8_eq (b idx : BitVec 64) (n k : Nat)
    (hn : idx.toNat = n) (hlt : n + k < 2 ^ 64) :
    b + (idx + BitVec.ofNat 64 k) * (8 : BitVec 64) = b + BitVec.ofNat 64 (8 * (n + k)) := by
  rw [bv64_mul8_eq]; congr 2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k n) hlt), Nat.mod_eq_of_lt hlt]
private theorem wp_load_u64_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs[n]'hn)) m) : wp Γ Q X (.load i64 (.var a) k) m := by
  rw [array64_isArray.split_mul_at b a xs n haddr hn] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; unfold cell64 at hm; unfold bytes; fperm hm
  exact FC.C0Stepper.wp_load_of Γ Q X i64 (.var a) k m (xs[n]'hn)
    (FC.C0Stepper.loadVal_toBytes_bv_of_bytes hcell FC.C0Stepper.ty_bytes_le_u64_8) hcont
private theorem wp_load_u64_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) : wp Γ Q X (.load i64 (.var a) k) m :=
  wp_load_u64_addr hm haddr hn (by rwa [← getD0_eq_getElem xs n hn])
private theorem wp_load_u64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) :
    wp Γ Q X (.load i64 (.var (b + BitVec.ofNat 64 n * (8 : BitVec 64))) k) m :=
  wp_load_u64_getD hm (Common.addr_mul8_imm b n) hn hcont
private theorem wp_load_u64_imm_elem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs[n]'hn)) m) :
    wp Γ Q X (.load i64 (.var (b + BitVec.ofNat 64 n * (8 : BitVec 64))) k) m :=
  wp_load_u64_addr hm (Common.addr_mul8_imm b n) hn hcont
private theorem wp_ldIdx_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont [i64]} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) :
    wp Γ Q X (ldIdx (Arg.var b) (Arg.imm (BitVec.ofNat 64 n)) k) m :=
  Common.wp_step_mul_i64 (Common.wp_step_add_i64 (wp_load_u64_imm n hm hn hcont))
private theorem wp_store_u64_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var a) k) m := by
  have hsp := array64_isArray.split_mul_at b a xs n haddr hn
  have hsr := array64_isArray.split_replace_mul_at b a xs v.val n haddr hn
  rw [hsp] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; unfold cell64 at hm; unfold bytes; fperm hm
  refine FC.C0Stepper.wp_store_i64_sep Γ Q X v (.var a) k m
    (Int.toBytes 8 (xs[n]'hn).toInt) _ hcell (Int.toBytes_length 8 _) fun hst => ?_
  apply hcont; rw [hsr]; change (cell64 a v.val ⋆ _ ⋆ _) _
  unfold cell64; unfold bytes at hst; fperm hst
private theorem wp_store_u64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var (b + BitVec.ofNat 64 n * (8 : BitVec 64))) k) m :=
  wp_store_u64_addr hm (Common.addr_mul8_imm b n) hn hcont
private theorem wp_stIdx_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (stIdx (Arg.var b) (Arg.imm (BitVec.ofNat 64 n)) v k) m :=
  Common.wp_step_mul_i64 (Common.wp_step_add_i64 (wp_store_u64_imm n hm hn hcont))
private theorem wp_store_u64_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {n : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (o : Nat)
    (hn : idx.toNat = n) (h64 : n + o < 2 ^ 64) (hlt : n + o < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set (n + o) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var (b + (idx + BitVec.ofNat 64 o) * (8 : BitVec 64))) k) m :=
  wp_store_u64_addr hm (bv64_add_k_mul8_eq b idx n o hn h64) hlt hcont
private theorem wp_ld_meta9 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Expr Val Cont [i64]}
    (hm : (array64 b ms ⋆ R) m) (hml : ms.length = 16)
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 2 0#64) (ms.getD 3 0#64)
      (ms.getD 4 0#64) (ms.getD 5 0#64) (ms.getD 6 0#64) (ms.getD 7 0#64) (ms.getD 8 0#64)) m) :
    wp Γ Q X (ldIdx (Arg.var b) (Arg.imm 0) fun v0 => ldIdx (Arg.var b) (Arg.imm 1) fun v1 =>
      ldIdx (Arg.var b) (Arg.imm 2) fun v2 => ldIdx (Arg.var b) (Arg.imm 3) fun v3 =>
      ldIdx (Arg.var b) (Arg.imm 4) fun v4 => ldIdx (Arg.var b) (Arg.imm 5) fun v5 =>
      ldIdx (Arg.var b) (Arg.imm 6) fun v6 => ldIdx (Arg.var b) (Arg.imm 7) fun v7 =>
      ldIdx (Arg.var b) (Arg.imm 8) fun v8 => k v0 v1 v2 v3 v4 v5 v6 v7 v8) m :=
  wp_ldIdx_imm 0 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 1 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 2 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 3 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 4 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 5 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 6 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 7 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 8 hm (hml ▸ d_true rfl) hk
private theorem wp_ld_meta7 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (array64 b ms ⋆ R) m) (hml : ms.length = 16)
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 3 0#64) (ms.getD 6 0#64)
      (ms.getD 7 0#64) (ms.getD 8 0#64) (ms.getD 10 0#64)) m) :
    wp Γ Q X (ldIdx (Arg.var b) (Arg.imm 0) fun v0 => ldIdx (Arg.var b) (Arg.imm 1) fun v1 =>
      ldIdx (Arg.var b) (Arg.imm 3) fun v3 => ldIdx (Arg.var b) (Arg.imm 6) fun v6 =>
      ldIdx (Arg.var b) (Arg.imm 7) fun v7 => ldIdx (Arg.var b) (Arg.imm 8) fun v8 =>
      ldIdx (Arg.var b) (Arg.imm 10) fun v10 => k v0 v1 v3 v6 v7 v8 v10) m :=
  wp_ldIdx_imm 0 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 1 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 3 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 6 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 7 hm (hml ▸ d_true rfl) <| wp_ldIdx_imm 8 hm (hml ▸ d_true rfl) <|
  wp_ldIdx_imm 10 hm (hml ▸ d_true rfl) hk
private theorem slot_mul_le (v nVars ss : Nat) (hv : v < nVars) :
    (2 + v) * ss + ss ≤ (nVars + 2) * ss := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ss
    (Nat.add_comm 2 v ▸ Nat.add_le_add_right (Nat.succ_le_of_lt hv) 2)
private theorem idx_mul_add_le (i n s : Nat) (hi : i < n) : i * s + s ≤ n * s := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
private theorem lt0_ge2 {n : Nat} (h : 2 ≤ n) : 0 < n := Nat.lt_of_lt_of_le (d_true rfl) h
private theorem lt1_ge2 {n : Nat} (h : 2 ≤ n) : 1 < n := Nat.lt_of_lt_of_le (d_true rfl) h
private theorem lt2_ge3 {n : Nat} (h : 3 ≤ n) : 2 < n := Nat.lt_of_lt_of_le (d_true rfl) h
private theorem ge2_of_add2 {m n : Nat} (h : 2 + m ≤ n) : 2 ≤ n :=
  Nat.le_trans (Nat.le_add_right 2 m) h
private theorem nat_lt_add_r {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem nat_add_lt_le {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2
private theorem nat_ne_add_lt {k a d : Nat} (h : k < a) : k ≠ a + d :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right a d))
private theorem nat_ne_add_pos {a d : Nat} (hd : 0 < d) : a ≠ a + d :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hd)
private theorem nat_ne_add_of_lt {a d1 d2 : Nat} (h : d1 < d2) : a + d1 ≠ a + d2 :=
  Nat.ne_of_lt (Nat.add_lt_add_left h a)
private theorem getD0_set3_all {P : Prop} (xs : List (BitVec 64)) (a : Nat) (v0 v1 v2 : BitVec 64)
    (ha : a + 2 < xs.length)
    (hk : let xs3 := ((xs.set a v0).set (a + 1) v1).set (a + 2) v2
      xs3.length = xs.length → (∀ k < a, xs3.getD k 0#64 = xs.getD k 0#64) →
      xs3.getD a 0#64 = v0 → xs3.getD (a + 1) 0#64 = v1 → xs3.getD (a + 2) 0#64 = v2 → P) : P := by
  have h0 : a < xs.length := nat_lt_add_r ha
  have h1 : a + 1 < (xs.set a v0).length :=
    (List.length_set ..).symm ▸ nat_add_lt_le (d_true rfl) ha
  have h2 : a + 2 < ((xs.set a v0).set (a + 1) v1).length :=
    ((List.length_set ..).trans (List.length_set ..)).symm ▸ ha
  refine hk ((List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..)))
    (fun k hk => ?_) ?_ ?_ ?_
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_lt hk), getD0_set_ne _ _ _ _ (nat_ne_add_lt hk),
      getD0_set_ne _ _ _ _ (Nat.ne_of_lt hk)]
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (d_true rfl : 0 < 2)),
      getD0_set_ne _ _ _ _ (nat_ne_add_pos (d_true rfl : 0 < 1)), getD0_set_self _ _ _ h0]
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_of_lt (d_true rfl : 1 < 2)), getD0_set_self _ _ _ h1]
  · exact getD0_set_self _ _ _ h2
private theorem getD0_set4_all {P : Prop} (xs : List (BitVec 64)) (a : Nat)
    (v0 v1 v2 v3 : BitVec 64) (ha : a + 3 < xs.length)
    (hk : let xs4 := (((xs.set a v0).set (a + 1) v1).set (a + 2) v2).set (a + 3) v3
      xs4.length = xs.length → (∀ k < a, xs4.getD k 0#64 = xs.getD k 0#64) →
      xs4.getD a 0#64 = v0 → xs4.getD (a + 1) 0#64 = v1 →
      xs4.getD (a + 2) 0#64 = v2 → xs4.getD (a + 3) 0#64 = v3 → P) : P := by
  have h0 : a < xs.length := nat_lt_add_r ha
  have h1 : a + 1 < (xs.set a v0).length :=
    (List.length_set ..).symm ▸ nat_add_lt_le (d_true rfl) ha
  have h2 : a + 2 < ((xs.set a v0).set (a + 1) v1).length :=
    ((List.length_set ..).trans (List.length_set ..)).symm ▸ nat_add_lt_le (d_true rfl) ha
  have h3 : a + 3 < (((xs.set a v0).set (a + 1) v1).set (a + 2) v2).length :=
    ((List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..))).symm ▸ ha
  refine hk ((List.length_set ..).trans ((List.length_set ..).trans
      ((List.length_set ..).trans (List.length_set ..)))) (fun k hk => ?_) ?_ ?_ ?_ ?_
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_lt hk), getD0_set_ne _ _ _ _ (nat_ne_add_lt hk),
      getD0_set_ne _ _ _ _ (nat_ne_add_lt hk), getD0_set_ne _ _ _ _ (Nat.ne_of_lt hk)]
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (d_true rfl : 0 < 3)),
      getD0_set_ne _ _ _ _ (nat_ne_add_pos (d_true rfl : 0 < 2)),
      getD0_set_ne _ _ _ _ (nat_ne_add_pos (d_true rfl : 0 < 1)), getD0_set_self _ _ _ h0]
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_of_lt (d_true rfl : 1 < 3)),
      getD0_set_ne _ _ _ _ (nat_ne_add_of_lt (d_true rfl : 1 < 2)), getD0_set_self _ _ _ h1]
  · rw [getD0_set_ne _ _ _ _ (nat_ne_add_of_lt (d_true rfl : 2 < 3)), getD0_set_self _ _ _ h2]
  · exact getD0_set_self _ _ _ h3
private theorem nat_mul_add_lt {i n s k : Nat} (hi : i < n) (hk : k < s) : i * s + k < n * s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (idx_mul_add_le i n s hi)
private theorem list_len6_eq {α : Type} {a b c d e f : List α} {s : Nat}
    (ha : a.length = s) (hb : b.length = s) (hc : c.length = s) (hd : d.length = s)
    (he : e.length = s) (hf : f.length = s) :
    (a ++ b ++ c ++ d ++ e ++ f).length = 6 * s := by
  simp only [List.length_append, ha, hb, hc, hd, he, hf]
  rw [show s + s + s + s + s + s = (1 + 1 + 1 + 1 + 1 + 1) * s by
    simp only [Nat.add_mul, Nat.one_mul]]
private theorem nat_lt_of_add_le {a b c : Nat} (h : a + b ≤ c) (hb : 0 < b) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem nat_le_of_mul_lt {a b s m : Nat} (ha : a < b) (hm : b * s < m) : a * s < m :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s (Nat.le_of_lt ha)) hm
private theorem bn_slot_arith {P : Prop} {idx maxFacts nVars maxLimbs ss fstr fsLen v : Nat}
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hmax : maxFacts * fstr < 2 ^ 32) (hidx : idx < maxFacts)
    (hfs : idx * fstr + fstr ≤ fsLen) (hv : v < nVars)
    (hk : let slotOff := idx * fstr + 1 + (2 + v) * ss
      slotOff + ss ≤ fsLen → 2 * ss ≤ (2 + v) * ss → 8 * (idx * fstr + 1 + (2 + v) * ss) < 2 ^ 64 →
      idx * fstr < slotOff → idx * fstr + 1 + maxLimbs + 2 ≤ slotOff →
      idx * fstr + 1 + ss + maxLimbs + 2 ≤ slotOff → P) : P := by
  have h1 := slot_mul_le v nVars ss hv
  have h3 : 2 * ss ≤ (2 + v) * ss := Nat.mul_le_mul_right ss (Nat.le_add_right 2 v)
  have h4 := idx_mul_add_le idx maxFacts fstr hidx
  have hleF : idx * fstr + 1 + (2 + v) * ss + ss ≤ idx * fstr + fstr := by
    rw [Nat.add_assoc (idx * fstr) 1 ((2 + v) * ss), Nat.add_assoc (idx * fstr) _ ss,
      Nat.add_assoc 1 _ ss]
    exact Nat.add_le_add_left (hfstr.symm ▸ Nat.add_le_add_left h1 1) _
  have hslotLe : idx * fstr + 1 + (2 + v) * ss + ss ≤ fsLen := Nat.le_trans hleF hfs
  have hlt32 : idx * fstr + 1 + (2 + v) * ss < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ss) (Nat.le_trans hleF h4)) hmax
  have h8 : 8 * (idx * fstr + 1 + (2 + v) * ss) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt32 (d_true rfl)) (d_true rfl)
  have hlt0 : idx * fstr < idx * fstr + 1 + (2 + v) * ss :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hss2 : ss + ss = 2 * ss := (Nat.two_mul ss).symm
  have h1ss : ss ≤ (2 + v) * ss := Nat.le_trans (Nat.le_add_right ss ss) (hss2 ▸ h3)
  have hdiv : idx * fstr + 1 + maxLimbs + 2 ≤ idx * fstr + 1 + (2 + v) * ss := by
    rw [Nat.add_assoc (idx * fstr + 1) maxLimbs 2, ← hss]; exact Nat.add_le_add_left h1ss _
  have hc : idx * fstr + 1 + ss + maxLimbs + 2 ≤ idx * fstr + 1 + (2 + v) * ss := by
    rw [Nat.add_assoc (idx * fstr + 1 + ss) maxLimbs 2, ← hss,
      Nat.add_assoc (idx * fstr + 1) ss ss, hss2]; exact Nat.add_le_add_left h3 _
  exact hk hslotLe h3 h8 hlt0 hdiv hc
private theorem bn_frame_arith {P : Prop} {sp maxDepth nVars maxLimbs ss fstr bsLen v : Nat}
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hmax : maxDepth * (fstr + 1) < 2 ^ 30) (hsp : sp < maxDepth)
    (hbs : sp * (fstr + 1) + (fstr + 1) ≤ bsLen) (hv : v < nVars)
    (hk : let rOff := sp * (fstr + 1) + 2 + (2 + v) * ss
      rOff + ss ≤ bsLen → 2 * ss ≤ (2 + v) * ss →
      8 * (sp * (fstr + 1) + 2 + (2 + v) * ss) < 2 ^ 64 →
      sp * (fstr + 1) < rOff → sp * (fstr + 1) + 1 < rOff →
      sp * (fstr + 1) + 2 + maxLimbs + 2 ≤ rOff →
      sp * (fstr + 1) + 2 + ss + maxLimbs + 2 ≤ rOff → P) : P := by
  have h1 := slot_mul_le v nVars ss hv
  have h4 := idx_mul_add_le sp maxDepth (fstr + 1) hsp
  have h3 : 2 * ss ≤ (2 + v) * ss := Nat.mul_le_mul_right ss (Nat.le_add_right 2 v)
  have hf1 : fstr + 1 = 2 + (nVars + 2) * ss := by
    rw [hfstr, Nat.add_comm 1 _, Nat.add_assoc, Nat.add_comm _ 2]
  have hleB : sp * (fstr + 1) + 2 + (2 + v) * ss + ss ≤ sp * (fstr + 1) + (fstr + 1) := by
    rw [Nat.add_assoc (sp * (fstr + 1)) 2 _, Nat.add_assoc (sp * (fstr + 1)) _ ss,
      Nat.add_assoc 2 _ ss]
    exact Nat.add_le_add_left (hf1.symm ▸ Nat.add_le_add_left h1 2) _
  have hrLe : sp * (fstr + 1) + 2 + (2 + v) * ss + ss ≤ bsLen := Nat.le_trans hleB hbs
  have hlt30 : sp * (fstr + 1) + 2 + (2 + v) * ss < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ss) (Nat.le_trans hleB h4)) hmax
  have h8 : 8 * (sp * (fstr + 1) + 2 + (2 + v) * ss) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt30 (d_true rfl)) (d_true rfl)
  have hlt0 : sp * (fstr + 1) < sp * (fstr + 1) + 2 + (2 + v) * ss :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) (Nat.le_add_right _ _)
  have hlt1 : sp * (fstr + 1) + 1 < sp * (fstr + 1) + 2 + (2 + v) * ss :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) (Nat.le_add_right _ _)
  have hss2 : ss + ss = 2 * ss := (Nat.two_mul ss).symm
  have h1ss : ss ≤ (2 + v) * ss := Nat.le_trans (Nat.le_add_right ss ss) (hss2 ▸ h3)
  have hdiv : sp * (fstr + 1) + 2 + maxLimbs + 2 ≤ sp * (fstr + 1) + 2 + (2 + v) * ss := by
    rw [Nat.add_assoc (sp * (fstr + 1) + 2) maxLimbs 2, ← hss]; exact Nat.add_le_add_left h1ss _
  have hc : sp * (fstr + 1) + 2 + ss + maxLimbs + 2 ≤ sp * (fstr + 1) + 2 + (2 + v) * ss := by
    rw [Nat.add_assoc (sp * (fstr + 1) + 2 + ss) maxLimbs 2, ← hss,
      Nat.add_assoc (sp * (fstr + 1) + 2) ss ss, hss2]; exact Nat.add_le_add_left h3 _
  exact hk hrLe h3 h8 hlt0 hlt1 hdiv hc
private theorem bn_c_slot_arith {P : Prop} {idx maxFacts nVars maxLimbs ss fstr fsLen : Nat}
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hmax : maxFacts * fstr < 2 ^ 32) (hidx : idx < maxFacts)
    (hfs : idx * fstr + fstr ≤ fsLen)
    (hk : let cOff := idx * fstr + 1 + ss
      cOff + ss ≤ fsLen → 8 * (idx * fstr + 1 + ss) < 2 ^ 64 →
      idx * fstr < cOff → idx * fstr + 1 + maxLimbs + 2 ≤ cOff →
      idx * fstr + 2 < fsLen → idx * fstr + 1 + 2 + maxLimbs ≤ fsLen → P) : P := by
  have h2s : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (Nat.le_add_left 2 nVars)
  have h4 := idx_mul_add_le idx maxFacts fstr hidx
  have hss2 : ss + ss = 2 * ss := (Nat.two_mul ss).symm
  have hleF : idx * fstr + 1 + ss + ss ≤ idx * fstr + fstr := by
    rw [Nat.add_assoc (idx * fstr) 1 ss, Nat.add_assoc (idx * fstr) _ ss,
      Nat.add_assoc 1 ss ss, hss2]
    exact Nat.add_le_add_left (hfstr.symm ▸ Nat.add_le_add_left h2s 1) _
  have hcLe : idx * fstr + 1 + ss + ss ≤ fsLen := Nat.le_trans hleF hfs
  have hlt32 : idx * fstr + 1 + ss < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ss) (Nat.le_trans hleF h4)) hmax
  have h8 : 8 * (idx * fstr + 1 + ss) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt32 (d_true rfl)) (d_true rfl)
  have hlt0 : idx * fstr < idx * fstr + 1 + ss :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hdiv : idx * fstr + 1 + maxLimbs + 2 ≤ idx * fstr + 1 + ss := by
    rw [Nat.add_assoc (idx * fstr + 1) maxLimbs 2, ← hss]; exact Nat.le_refl _
  have hssGe2 : 2 ≤ ss := hss ▸ Nat.le_add_left 2 maxLimbs
  have hlt2 : idx * fstr + 2 < fsLen := by
    have h1 : idx * fstr + 1 + 2 ≤ idx * fstr + 1 + ss + ss :=
      Nat.le_trans (Nat.add_le_add_left hssGe2 _) (Nat.le_add_right _ ss)
    have h2 : idx * fstr + 2 < idx * fstr + 1 + 2 := by
      rw [Nat.add_assoc (idx * fstr) 1 2]; exact Nat.add_lt_add_left (d_true rfl : 2 < 1 + 2) _
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 hcLe)
  have hdivB : idx * fstr + 1 + 2 + maxLimbs ≤ fsLen := by
    rw [Nat.add_assoc (idx * fstr + 1) 2 maxLimbs, Nat.add_comm 2 maxLimbs, ← hss]
    exact Nat.le_trans (Nat.le_add_right _ ss) hcLe
  exact hk hcLe h8 hlt0 hdiv hlt2 hdivB
private theorem bn_rc_slot_arith {P : Prop} {sp maxDepth nVars maxLimbs ss fstr bsLen : Nat}
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hmax : maxDepth * (fstr + 1) < 2 ^ 30) (hsp : sp < maxDepth)
    (hbs : sp * (fstr + 1) + (fstr + 1) ≤ bsLen)
    (hk : let rcOff := sp * (fstr + 1) + 2 + ss
      rcOff + ss ≤ bsLen → 8 * (sp * (fstr + 1) + 2 + ss) < 2 ^ 64 →
      sp * (fstr + 1) < rcOff → sp * (fstr + 1) + 1 < rcOff →
      sp * (fstr + 1) + 2 + maxLimbs + 2 ≤ rcOff → sp * (fstr + 1) + 3 < bsLen →
      sp * (fstr + 1) + 2 + 2 + maxLimbs ≤ bsLen → P) : P := by
  have h2s : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (Nat.le_add_left 2 nVars)
  have h4 := idx_mul_add_le sp maxDepth (fstr + 1) hsp
  have hss2 : ss + ss = 2 * ss := (Nat.two_mul ss).symm
  have hf1 : fstr + 1 = 2 + (nVars + 2) * ss := by
    rw [hfstr, Nat.add_comm 1 _, Nat.add_assoc, Nat.add_comm _ 2]
  have hleB : sp * (fstr + 1) + 2 + ss + ss ≤ sp * (fstr + 1) + (fstr + 1) := by
    rw [Nat.add_assoc (sp * (fstr + 1)) 2 ss, Nat.add_assoc (sp * (fstr + 1)) _ ss,
      Nat.add_assoc 2 ss ss, hss2]
    exact Nat.add_le_add_left (hf1.symm ▸ Nat.add_le_add_left h2s 2) _
  have hrcLe : sp * (fstr + 1) + 2 + ss + ss ≤ bsLen := Nat.le_trans hleB hbs
  have hlt30 : sp * (fstr + 1) + 2 + ss < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ss) (Nat.le_trans hleB h4)) hmax
  have h8 : 8 * (sp * (fstr + 1) + 2 + ss) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt30 (d_true rfl)) (d_true rfl)
  have hlt0 : sp * (fstr + 1) < sp * (fstr + 1) + 2 + ss :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) (Nat.le_add_right _ _)
  have hlt1 : sp * (fstr + 1) + 1 < sp * (fstr + 1) + 2 + ss :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) (Nat.le_add_right _ _)
  have hdiv : sp * (fstr + 1) + 2 + maxLimbs + 2 ≤ sp * (fstr + 1) + 2 + ss := by
    rw [Nat.add_assoc (sp * (fstr + 1) + 2) maxLimbs 2, ← hss]; exact Nat.le_refl _
  have hssGe2 : 2 ≤ ss := hss ▸ Nat.le_add_left 2 maxLimbs
  have hlt3 : sp * (fstr + 1) + 3 < bsLen := by
    have h1 : sp * (fstr + 1) + 2 + 2 ≤ sp * (fstr + 1) + 2 + ss + ss :=
      Nat.le_trans (Nat.add_le_add_left hssGe2 _) (Nat.le_add_right _ ss)
    have h2 : sp * (fstr + 1) + 3 < sp * (fstr + 1) + 2 + 2 := by
      rw [Nat.add_assoc (sp * (fstr + 1)) 2 2]; exact Nat.add_lt_add_left (d_true rfl : 3 < 2 + 2) _
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 hrcLe)
  have hdivB : sp * (fstr + 1) + 2 + 2 + maxLimbs ≤ bsLen := by
    rw [Nat.add_assoc (sp * (fstr + 1) + 2) 2 maxLimbs, Nat.add_comm 2 maxLimbs, ← hss]
    exact Nat.le_trans (Nat.le_add_right _ ss) hrcLe
  exact hk hrcLe h8 hlt0 hlt1 hdiv hlt3 hdivB
private theorem mul_2add_ss_toNat (v ssBv : BitVec 64) (ss : Nat)
    (hv : v.toNat ≤ 4096) (hss : ss ≤ 66) (hssBv : ssBv.toNat = ss) :
    (((2 : BitVec 64) + v) * ssBv).toNat = (2 + v.toNat) * ss := by
  have h2vLe : 2 + v.toNat ≤ 4098 := Nat.add_le_add_left hv 2
  have h2v : ((2 : BitVec 64) + v).toNat = 2 + v.toNat := by
    rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2vLe (d_true rfl))]
  rw [BitVec.toNat_mul, hssBv, h2v,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul h2vLe hss) (d_true rfl))]
private theorem bn_idx_bounds {P : Prop} (nVars maxFacts maxDepth maxLimbs ss fstr : Nat)
    (hnv : nVars ≤ 4096) (hmf : maxFacts ≤ 4096) (hmd : maxDepth ≤ 256)
    (hml64 : maxLimbs ≤ 64) (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hk : ss ≤ 66 → fstr ≤ 270469 → maxFacts * fstr < 2 ^ 32 →
      maxDepth * (fstr + 1) < 2 ^ 30 → 2 * ss ≤ (nVars + 2) * ss → P) : P := by
  have h1 : ss ≤ 66 := hss ▸ Nat.add_le_add_right hml64 2
  have h2 : fstr ≤ 270469 :=
    hfstr ▸ Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right hnv 2) h1) 1
  have h3 : maxFacts * fstr < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hmf h2) (d_true rfl)
  have h4 : maxDepth * (fstr + 1) < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hmd (Nat.add_le_add_right h2 1)) (d_true rfl)
  exact hk h1 h2 h3 h4 (Nat.mul_le_mul_right ss (Nat.le_add_left 2 nVars))
private theorem with_tmp_split6 {P : Prop} {tmp : BitVec 64} {ts : List (BitVec 64)} {tstr : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hts : ts.length = 6 * tstr) (hm : (array64 tmp ts ⋆ R) m)
    (hk : ∀ t0 t1 t2 t3 t4 t5 : List (BitVec 64),
      t0.length = tstr → t1.length = tstr → t2.length = tstr →
      t3.length = tstr → t4.length = tstr → t5.length = tstr →
      ((array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5) ⋆ R) m → P) : P := by
  obtain ⟨t0, t1, t2, t3, t4, t5, h0, h1, h2, h3, h4, h5, hm6⟩ := bn_tmp_split6_sep hts hm
  exact hk t0 t1 t2 t3 t4 t5 h0 h1 h2 h3 h4 h5 hm6
private theorem take_drop2_slice {xs sl : List (BitVec 64)} {off ss n : Nat}
    (hsl : sl = (xs.drop off).take ss) (hn : n + 2 ≤ ss) (hb : off + ss ≤ xs.length) :
    (sl.drop 2).take n = (xs.drop (off + 2)).take n := by
  have hlen : sl.length = ss := by rw [hsl]; exact take_drop_len hb
  have hn1 : n ≤ ss - 2 := Nat.le_sub_of_add_le hn
  have hn2 : n ≤ xs.length - (off + 2) :=
    Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_assoc off 2 n ▸
      Nat.add_le_add_left (Nat.add_comm 2 n ▸ hn) off) hb)
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hlen, List.length_take, List.length_drop,
      Nat.min_eq_left hn1, Nat.min_eq_left hn2]
  · intro k hk1 _
    simp only [hsl, List.getElem_take, List.getElem_drop]
    congr 1; exact (Nat.add_assoc off 2 k).symm
private theorem sep_slice_out {a : BitVec 64} {xs : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
      (array64 a (xs.take off) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆ R)) m := by
  rw [array64_slice_out a xs off len hb] at hm; fperm hm
private theorem sep_slice_in {a : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hy : ys.length = len)
    (hm : (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆ (array64 a (xs.take off) ⋆
      array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆ R)) m) :
    (array64 a (xs.take off ++ ys ++ xs.drop (off + len)) ⋆ R) m := by
  rw [← array64_slice_in a xs ys off len hb hy]; fperm hm
private def sliceRest (a : BitVec 64) (xs : List (BitVec 64)) (off len : Nat) :
    Mem 64 → Prop :=
  array64 a (xs.take off) ⋆ array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))
private theorem sep_slice_back {a : BitVec 64} {xs : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hm : (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆ (array64 a
      (xs.take off) ⋆ array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆
      R)) m) : (array64 a xs ⋆ R) m := by
  rw [array64_slice_out a xs off len hb]; fperm hm
private theorem sep_slice_out_at {a p : BitVec 64} {xs sl : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (hm : (array64 a xs ⋆ R) m)
    (hsl : sl = (xs.drop off).take len := by rfl) :
    (array64 p sl ⋆ (sliceRest a xs off len ⋆ R)) m := by
  unfold sliceRest; rw [hp, hsl]; fperm (sep_slice_out hb hm)
private theorem sep_slice_in_at {a p : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hy : ys.length = len)
    (hp : p = a + BitVec.ofNat 64 (8 * off))
    (hm : (array64 p ys ⋆ (sliceRest a xs off len ⋆ R)) m) :
    (array64 a (xs.take off ++ ys ++ xs.drop (off + len)) ⋆ R) m := by
  unfold sliceRest at hm; rw [hp] at hm; exact sep_slice_in hb hy (by fperm hm)
private theorem sep_slice_back_at {a p : BitVec 64} {xs sl : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hp : p = a + BitVec.ofNat 64 (8 * off))
    (hm : (array64 p sl ⋆ (sliceRest a xs off len ⋆ R)) m)
    (hsl : sl = (xs.drop off).take len := by rfl) :
    (array64 a xs ⋆ R) m := by
  unfold sliceRest at hm; rw [hp, hsl] at hm
  exact sep_slice_back hb (by fperm hm)
private theorem and_drop4 {A B C D E : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) : E := h.2.2.2.2
private theorem s3_sw {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := fperm% h
private theorem s3_u {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := fperm% h
private theorem s3_a {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := fperm% h
private theorem s4_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := fperm% h
private theorem s4_3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := fperm% h
private theorem s4_f1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := fperm% h
private theorem s4_po1 {A C G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (A ⋆ C ⋆ R))) m) : (C ⋆ (G ⋆ S ⋆ A ⋆ R)) m := fperm% h
private theorem s4_po2 {A G H S T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (T ⋆ (G ⋆ S ⋆ A ⋆ R))) m) : (G ⋆ H ⋆ (S ⋆ T ⋆ A ⋆ R)) m := fperm% h
private theorem s4_pi1 {A G H S T R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ H ⋆ (S ⋆ T ⋆ A ⋆ R)) m) : (G ⋆ (S ⋆ (H ⋆ T ⋆ A ⋆ R))) m := fperm% h
private theorem s4_pi2 {A B H T R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (H ⋆ T ⋆ A ⋆ R)) m) : (H ⋆ (T ⋆ (A ⋆ B ⋆ R))) m := fperm% h
private theorem s4_pdn {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ (B ⋆ C ⋆ R)) m := fperm% h
private theorem s6_1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_2 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_f2 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_f3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_21 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_23 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_35 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := fperm% h
private theorem s6_f5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_12 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_f12 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_123 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ R)) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_bo {A B D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R))) m) : (A ⋆ B ⋆ G ⋆ (S ⋆ D ⋆ E ⋆ R)) m := fperm% h
private theorem s6_bi {A B D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ G ⋆ (S ⋆ D ⋆ E ⋆ R)) m) : (G ⋆ (S ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R))) m := fperm% h
private theorem s6_upi {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ C ⋆ D ⋆ (A ⋆ E ⋆ R)) m := fperm% h
private theorem s6_upo {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ D ⋆ (A ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_uci {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m) : (C ⋆ E ⋆ (A ⋆ B ⋆ D ⋆ R)) m := fperm% h
private theorem s6_uco {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ E ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := fperm% h
private theorem s6_hn {B C D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R))) m) : (G ⋆ D ⋆ (E ⋆ C ⋆ B ⋆ S ⋆ R)) m := fperm% h
private theorem s6_hb {B C D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ D ⋆ (E ⋆ C ⋆ B ⋆ S ⋆ R)) m) : (G ⋆ (S ⋆ (D ⋆ E ⋆ C ⋆ B ⋆ R))) m := fperm% h
private theorem s6_ho {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (D ⋆ E ⋆ C ⋆ B ⋆ R)) m) : (E ⋆ (D ⋆ C ⋆ B ⋆ A ⋆ R)) m := fperm% h
private theorem s6_hm {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (D ⋆ C ⋆ B ⋆ A ⋆ R)) m) : (B ⋆ (D ⋆ E ⋆ C ⋆ A ⋆ R)) m := fperm% h
private theorem s6_ha {A C D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (D ⋆ E ⋆ C ⋆ A ⋆ R))) m) : (D ⋆ E ⋆ G ⋆ C ⋆ (S ⋆ A ⋆ R)) m := fperm% h
private theorem s6_hr {A C D E G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ E ⋆ G ⋆ C ⋆ (S ⋆ A ⋆ R)) m) : (G ⋆ (S ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R))) m := fperm% h
private theorem s7_12 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ R)) m := fperm% h
private theorem s7_f12 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := fperm% h
private theorem s7_12e {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ E ⋆ (C ⋆ D ⋆ F ⋆ R)) m := fperm% h
private theorem s7_f12e {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ E ⋆ (C ⋆ D ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := fperm% h
private theorem s7_e3 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ E ⋆ (C ⋆ D ⋆ F ⋆ R)) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ R)) m := fperm% h
private theorem s7_f3 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := fperm% h
private theorem s7_ta {A B D E F G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ R))) m) : (G ⋆ E ⋆ F ⋆ D ⋆ (S ⋆ A ⋆ B ⋆ R)) m := fperm% h
private theorem s7_tb {A B D E F G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ E ⋆ F ⋆ D ⋆ (S ⋆ A ⋆ B ⋆ R)) m) : (G ⋆ (S ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ R))) m := fperm% h
private theorem s7_t3 {A B D E F G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ E ⋆ F ⋆ D ⋆ (S ⋆ A ⋆ B ⋆ R)) m) : (F ⋆ (G ⋆ (S ⋆ A ⋆ B ⋆ D ⋆ E ⋆ R))) m := fperm% h
private theorem s7_tr {A B D E F G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ F ⋆ (S ⋆ A ⋆ B ⋆ D ⋆ E ⋆ R)) m) : (G ⋆ (S ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ R))) m := fperm% h
private theorem s_pi {G1 G2 F1 F2 FR : Mem 64 → Prop} {m : Mem 64}
    (h : ((G1 ⋆ G2) ⋆ (F1 ⋆ F2) ⋆ FR) m) : (G2 ⋆ F2 ⋆ (G1 ⋆ F1 ⋆ FR)) m := fperm% h
private theorem s_po {G1 G2 F1 F2 FR : Mem 64 → Prop} {m : Mem 64}
    (h : (G2 ⋆ F2 ⋆ (G1 ⋆ F1 ⋆ FR)) m) : ((G1 ⋆ G2) ⋆ (F1 ⋆ F2) ⋆ FR) m := fperm% h
private theorem s_no1 {B G S R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ (S ⋆ (B ⋆ R))) m) : (B ⋆ (G ⋆ S ⋆ R)) m := fperm% h
private theorem s_no2 {G H S T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (T ⋆ (G ⋆ S ⋆ R))) m) : (G ⋆ H ⋆ (S ⋆ T ⋆ R)) m := fperm% h
private theorem s_ni1 {G H S T R : Mem 64 → Prop} {m : Mem 64}
    (h : (G ⋆ H ⋆ (S ⋆ T ⋆ R)) m) : (G ⋆ (S ⋆ (H ⋆ T ⋆ R))) m := fperm% h
private theorem s_ni2 {A H T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (H ⋆ T ⋆ R)) m) : (H ⋆ (T ⋆ (A ⋆ R))) m := fperm% h
private theorem s_ndn {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := fperm% h
private theorem s9_h {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m) :
    (C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (A ⋆ B ⋆ H ⋆ R)) m := fperm% h
private theorem s9_fh {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (A ⋆ B ⋆ H ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m := fperm% h
private theorem s9_n {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (A ⋆ B ⋆ H ⋆ R)) m) :
    (C ⋆ D ⋆ (A ⋆ B ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m := fperm% h
private theorem s9_m {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ (A ⋆ B ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m) :
    (B ⋆ (C ⋆ D ⋆ A ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m := fperm% h
private theorem s9_fm {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C ⋆ D ⋆ A ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m := fperm% h
private theorem s_t6i {A B C D T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ (T4 ⋆ T5) ⋆ D ⋆ R)) m := fperm% h
private theorem s_t6o {A B C D T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T4 ⋆ T5) ⋆ R) m) :
    ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := fperm% h
private theorem s_t6jf {A B C D T0 T1 T2 T3 T45 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ T45 ⋆ D ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T45 ⋆ R) m := fperm% h
private theorem s_t6pf {A B C D T0 T1 T2 T3 T45 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ T45 ⋆ D ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T45 ⋆ R)) m := fperm% h
private theorem s_t6pf2 {A B C D T0 T1 T2 T3 T45 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T45 ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T45 ⋆ R) m := fperm% h
private theorem s_t6re {A B C D T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ ((T4 ⋆ T5) ⋆ R)) m) :
    ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := fperm% h
private theorem s_csp {D C F T R : Mem 64 → Prop} {m : Mem 64}
    (h : ((D ⋆ C ⋆ F) ⋆ T ⋆ R) m) : (D ⋆ (C ⋆ (F ⋆ T ⋆ R))) m := fperm% h
private theorem s_ct {D C F T R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (C ⋆ (F ⋆ T ⋆ R))) m) : (T ⋆ (D ⋆ C ⋆ F ⋆ R)) m := fperm% h
private theorem s_cdi {D1 D2 C1 C2 F T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ ((D1 ⋆ D2) ⋆ (C1 ⋆ C2) ⋆ F ⋆ R)) m) :
    (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ (T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ F ⋆ R)) m := fperm% h
private theorem s_cc1 {C2 D2 T0 T1 C1 D1 T25 F R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ T25 ⋆ F ⋆ R)) m) :
    (C1 ⋆ (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ D1 ⋆ T25 ⋆ F ⋆ R)) m := fperm% h
private theorem s_cd1 {C2 D2 T0 T1 C1 D1 T25 F R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ T25 ⋆ F ⋆ R)) m) :
    (D1 ⋆ (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ C1 ⋆ T25 ⋆ F ⋆ R)) m := fperm% h
private theorem s_ct1 {C2 D2 T0 T1 C1 D1 T25 F R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ T25 ⋆ F ⋆ R)) m) :
    (T1 ⋆ (C2 ⋆ D2 ⋆ T0 ⋆ C1 ⋆ D1 ⋆ T25 ⋆ F ⋆ R)) m := fperm% h
private theorem s_cdo {D1 D2 C1 C2 F T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ (T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ F ⋆ R)) m) :
    ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ ((D1 ⋆ D2) ⋆ (C1 ⋆ C2) ⋆ F ⋆ R)) m := fperm% h
private theorem s_cre {D C F T R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (D ⋆ C ⋆ F ⋆ R)) m) : ((D ⋆ C ⋆ F) ⋆ (T ⋆ R)) m := fperm% h
private theorem sbnSlotWf_neg_copy (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length) :
    let s1 := src.getD 1 0#64
    let neg' := if s1 = 0#64 then 0#64 else src.getD 0 0#64 ^^^ 1#64
    let out := neg' :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs ∧
      decodeSbnAt out 0 = -decodeSbnAt src 0 := by
  let s0 := src.getD 0 0#64; let s1 := src.getD 1 0#64
  let neg' := if s1 = 0#64 then 0#64 else s0 ^^^ 1#64
  have hs0Bv : s0 = 0#64 ∨ s0 = 1#64 :=
    hwf.2.1.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  have h01 : neg'.toNat = 0 ∨ neg'.toNat = 1 := by
    dsimp only [neg']; by_cases h1 : s1 = 0#64
    · simp only [h1, ↓reduceIte]; left; rfl
    · simp only [h1, ↓reduceIte]; rcases hs0Bv with h0 | h1'
      · right; rw [h0]; rfl
      · left; rw [h1']; rfl
  rcases sbnSlotWf_hdr_copy neg' src dst maxLimbs hwf hdst h01
    (fun hz => by have h1 : s1 = 0#64 := BitVec.eq_of_toNat_eq hz; simp [neg', h1]) with
    ⟨hL, hW, hD⟩
  refine ⟨hL, hW, ?_⟩
  rw [hD]; unfold decodeSbnAt; dsimp only [neg', s0, s1]; simp only [Nat.zero_add]
  by_cases hs1 : src.getD 1 0#64 = 0#64
  · simp only [hs1, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, limbsVal]
    by_cases h0 : (src.getD 0 0#64).toNat = 0
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceIte]; rfl
  · simp only [hs1, ↓reduceIte]
    rcases hs0Bv with h0 | h1
    · change src.getD 0 0#64 = 0#64 at h0; rw [h0]; rfl
    · change src.getD 0 0#64 = 1#64 at h1; rw [h1]; simp [Int.neg_neg]
private theorem bnFrame_splice_pre (bs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr sp off len j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ bs.length) (hy : ys.length = len)
    (hj : j < sp) (hoff : sp * (fstr + 1) ≤ off)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    let bs' := bs.take off ++ ys ++ bs.drop (off + len)
    bnFrameSlotsWf bs' nVars maxLimbs ss fstr j ∧
      decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := by
  have hlen : (bs.take off ++ ys ++ bs.drop (off + len)).length = bs.length :=
    list_splice_length bs ys off len hb hy
  have hle0 : (j + 1) * (fstr + 1) ≤ sp * (fstr + 1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have hle : j * (fstr + 1) + (fstr + 1) ≤ sp * (fstr + 1) := by rwa [Nat.succ_mul] at hle0
  have hbnd : (j + 1) * (fstr + 1) ≤ (bs.take off ++ ys ++ bs.drop (off + len)).length :=
    hlen.symm ▸ Nat.le_trans hle0 (Nat.le_trans hoff (Nat.le_trans (Nat.le_add_right off len) hb))
  have heq : ∀ k < fstr + 1,
      (bs.take off ++ ys ++ bs.drop (off + len)).getD (j * (fstr + 1) + k) 0#64 =
        bs.getD (j * (fstr + 1) + k) 0#64 := fun k hk =>
    list_splice_getD_lt bs ys off len (j * (fstr + 1) + k) hb
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans hle hoff))
  exact ⟨bnFrameSlotsWf_of_eq_region bs _ nVars maxLimbs ss fstr j hss hfstr hbnd heq hwf,
    decodeBnFrame_of_eq_region bs _ nVars maxLimbs ss fstr j hss hfstr hbnd heq hwf⟩
private theorem bnFact_splice_keep (fs0 fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ fs.length) (hy : ys.length = len) (hoff : nFacts * fstr ≤ off)
    (hpreWf : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i)
    (hpreDec : ∀ i, i < nFacts →
      decodeBnFact fs nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + len)
    (∀ i, i < nFacts → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
      (∀ i, i < nFacts → decodeBnFact fs' nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) :=
  let h := bnFact_splice_preserves_lt fs ys nVars maxLimbs ss fstr nFacts off len
    hss hfstr hb hy hoff hpreWf
  ⟨fun i hi => (h i hi).2, fun i hi => (h i hi).1.trans (hpreDec i hi)⟩
private theorem bnFrame_splice_keep (bs0 bs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr sp off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ bs.length) (hy : ys.length = len) (hoff : sp * (fstr + 1) ≤ off)
    (hpreWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hpreDec : ∀ j, j < sp →
      decodeBnFrame bs nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) :
    let bs' := bs.take off ++ ys ++ bs.drop (off + len)
    (∀ j, j < sp → bnFrameSlotsWf bs' nVars maxLimbs ss fstr j) ∧
      (∀ j, j < sp → decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) :=
  ⟨fun j hj => (bnFrame_splice_pre bs ys nVars maxLimbs ss fstr sp off len j hss hfstr hb hy hj
      hoff (hpreWf j hj)).1,
   fun j hj => (bnFrame_splice_pre bs ys nVars maxLimbs ss fstr sp off len j hss hfstr hb hy hj
      hoff (hpreWf j hj)).2.trans (hpreDec j hj)⟩
private theorem nat_add2_sub1 {o n : Nat} (hp : 0 < n) : o + 2 + n - 1 = o + (2 + n - 1) := by
  rw [Nat.add_assoc o 2 n, Nat.add_sub_assoc (Nat.le_trans hp (Nat.le_add_left n 2))]
private theorem sbnSlot_of_shifted_eq (ws1 ws2 : List (BitVec 64)) (o1 o2 maxLimbs : Nat)
    (h1 : o1 + 2 + maxLimbs ≤ ws1.length)
    (heq : ∀ k, k < maxLimbs + 2 → ws1.getD (o1 + k) 0#64 = ws2.getD (o2 + k) 0#64)
    (hwf : sbnSlotWf ws2 o2 maxLimbs) :
    sbnSlotWf ws1 o1 maxLimbs ∧ decodeSbnAt ws1 o1 = decodeSbnAt ws2 o2 := by
  rcases hwf with ⟨h2, hneg, hle, hz, hnz⟩
  have g0 : ws1.getD o1 0#64 = ws2.getD o2 0#64 :=
    by simpa only [Nat.add_zero] using heq 0 (Nat.add_pos_right maxLimbs (d_true rfl))
  have g1 : ws1.getD (o1 + 1) 0#64 = ws2.getD (o2 + 1) 0#64 :=
    heq 1 (Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_add_left 2 maxLimbs))
  refine ⟨⟨h1, by rw [g0]; exact hneg, by rw [g1]; exact hle,
    fun h0 => by rw [g0]; exact hz (by rwa [g1] at h0), fun hp => ?_⟩, ?_⟩
  · rw [g1] at hp ⊢; let n := (ws2.getD (o2 + 1) 0#64).toNat
    have hnLt : 2 + n - 1 < maxLimbs + 2 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_left (d_true rfl) n) (d_true rfl))
        (Nat.add_comm 2 n ▸ Nat.add_le_add_right hle 2)
    rw [nat_add2_sub1 hp, heq (2 + n - 1) hnLt, ← nat_add2_sub1 hp]; exact hnz hp
  · unfold decodeSbnAt; dsimp only; rw [g0, g1]; let n := (ws2.getD (o2 + 1) 0#64).toNat
    have hle' : n ≤ maxLimbs := hle
    have hn1 : n ≤ ws1.length - (o1 + 2) :=
      Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left hle' _) h1)
    have hn2 : n ≤ ws2.length - (o2 + 2) :=
      Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left hle' _) h2)
    have htk : (ws1.drop (o1 + 2)).take n = (ws2.drop (o2 + 2)).take n := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_drop, List.length_take, List.length_drop,
          Nat.min_eq_left hn1, Nat.min_eq_left hn2]
      · intro k hk1 _
        have hk : k < n := by
          rw [List.length_take, List.length_drop, Nat.min_eq_left hn1] at hk1; exact hk1
        have h2k : 2 + k < maxLimbs + 2 :=
          Nat.add_comm 2 k ▸ Nat.add_lt_add_right (Nat.lt_of_lt_of_le hk hle') 2
        have hlt1 : o1 + (2 + k) < ws1.length :=
          Nat.add_assoc o1 2 k ▸
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk hle') _) h1
        have hlt2 : o2 + (2 + k) < ws2.length :=
          Nat.add_assoc o2 2 k ▸
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk hle') _) h2
        have hthis := heq (2 + k) h2k
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
          List.getElem?_eq_getElem hlt2, Option.getD_some] at hthis
        simpa only [List.getElem_take, List.getElem_drop, Nat.add_assoc] using hthis
    rw [htk]
private theorem bnFact_of_frame_copy (fs' bs : List (BitVec 64))
    (nVars maxLimbs ss fstr dstIdx srcIdx : Nat) (hss : ss = maxLimbs + 2)
    (hfstr : fstr = 1 + (nVars + 2) * ss) (hdstBnd : dstIdx * fstr + fstr ≤ fs'.length)
    (hfrWf : bnFrameSlotsWf bs nVars maxLimbs ss fstr srcIdx) (hget : ∀ k, k < fstr →
      fs'.getD (dstIdx * fstr + k) 0#64 = bs.getD (srcIdx * (fstr + 1) + 1 + k) 0#64) :
    bnFactSlotsWf fs' nVars maxLimbs ss fstr dstIdx ∧
      decodeBnFact fs' nVars ss fstr dstIdx = (decodeBnFrame bs nVars ss fstr srcIdx).rhs := by
  have hall : ∀ s, s < nVars + 2 → sbnSlotWf fs' (dstIdx * fstr + 1 + s * ss) maxLimbs ∧
      decodeSbnAt fs' (dstIdx * fstr + 1 + s * ss) =
        decodeSbnAt bs (srcIdx * (fstr + 1) + 2 + s * ss) := fun s hs => by
    have hmul : (s + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul] at hmul
    have h1 : dstIdx * fstr + 1 + s * ss + 2 + maxLimbs ≤ fs'.length := by
      rw [Nat.add_assoc (dstIdx * fstr + 1 + s * ss) 2 maxLimbs, Nat.add_comm 2 maxLimbs, ← hss,
        Nat.add_assoc (dstIdx * fstr) 1 (s * ss), Nat.add_assoc (dstIdx * fstr) _ ss,
        Nat.add_assoc 1 (s * ss) ss]
      exact Nat.le_trans (Nat.add_le_add_left (hfstr.symm ▸ Nat.add_le_add_left hmul 1) _) hdstBnd
    refine sbnSlot_of_shifted_eq fs' bs _ _ maxLimbs h1 (fun k hk => ?_) (hfrWf s hs)
    have hkF : 1 + s * ss + k < fstr :=
      hfstr.symm ▸ Nat.add_assoc 1 (s * ss) k ▸ Nat.add_lt_add_left
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hss.symm ▸ hk) _) hmul) 1
    have hL : dstIdx * fstr + (1 + s * ss + k) = dstIdx * fstr + 1 + s * ss + k := by
      rw [← Nat.add_assoc, ← Nat.add_assoc]
    have hR : srcIdx * (fstr + 1) + 1 + (1 + s * ss + k) =
        srcIdx * (fstr + 1) + 2 + s * ss + k := by
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc (srcIdx * (fstr + 1)) 1 1]
    have hg := hget (1 + s * ss + k) hkF; rwa [hL, hR] at hg
  refine ⟨fun s hs => (hall s hs).1, ?_⟩
  unfold decodeBnFact decodeBnFrame; dsimp only
  have hk0 := hget 0 (hfstr.symm ▸ Nat.add_pos_left (d_true rfl) _)
  simp only [Nat.add_zero] at hk0
  have hd := (hall 0 (Nat.add_pos_right nVars (d_true rfl))).2
  have hc := (hall 1 (Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_add_left 2 nVars))).2
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hd hc
  rw [hk0, hd, hc]; congr 1; apply List.map_congr_left; intro u hu
  exact (hall (2 + u) (Nat.add_comm 2 u ▸ Nat.add_lt_add_right (List.mem_range.mp hu) 2)).2
private theorem decodeSbnAt_pos_of_wf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs)
    (hneg0 : ws.getD off 0#64 = 0#64) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    0 < decodeSbnAt ws off := by
  rw [decodeSbnAt_eq_signedInt]
  simp only [hneg0, BitVec.toNat_ofNat, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false]
  exact signedInt_pos (limbsVal_pos_of_sbnSlotWf ws off maxLimbs hwf hne)
private theorem decodeSbnAt_ne_zero_of_wf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    decodeSbnAt ws off ≠ 0 := by
  rw [decodeSbnAt_eq_signedInt]
  exact signedInt_ne_zero _ (limbsVal_pos_of_sbnSlotWf ws off maxLimbs hwf hne)
private theorem decodeSbnAt_not_dvd_of_mod_ne (ws : List (BitVec 64)) (offD offC : Nat)
    (hnegD : ws.getD offD 0#64 = 0#64)
    (hmod : limbsVal ((ws.drop (offC + 2)).take (ws.getD (offC + 1) 0#64).toNat) %
      limbsVal ((ws.drop (offD + 2)).take (ws.getD (offD + 1) 0#64).toNat) ≠ 0) :
    ¬ (decodeSbnAt ws offD ∣ decodeSbnAt ws offC) := by
  rw [decodeSbnAt_eq_signedInt ws offD, decodeSbnAt_eq_signedInt ws offC]
  simp only [hnegD, BitVec.toNat_ofNat, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false,
    signedInt, Bool.false_eq_true, ↓reduceIte]
  exact signedInt_not_dvd_of_mod_ne _ hmod
private theorem ptr_off_add3 (p a b c : BitVec 64) (na nb nc : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc)
    (_hsum : 8 * (na + nb + nc) < 2 ^ 64) :
    p + a * (8 : BitVec 64) + b * (8 : BitVec 64) + c * (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (na + nb + nc)) :=
  ptr_off_add3_eq p a b c na nb nc ha hb hc
private theorem ptr_off_add2 (p a b : BitVec 64) (na nb : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (_hsum : 8 * (na + nb) < 2 ^ 64) :
    p + a * (8 : BitVec 64) + b * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * (na + nb)) :=
  ptr_off_add2_eq p a b na nb ha hb
private theorem ptr_off_add1 (p a : BitVec 64) (na : Nat) (ha : a.toNat = na)
    (_hsum : 8 * na < 2 ^ 64) :
    p + a * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * na) :=
  ptr_off_add1_eq p a na ha
private noncomputable abbrev sbnNegCopyGroupExpr (srcPtr dstPtr d0 : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
    Expr.store (t := i64) (Arg.var png.fst) (Arg.var d0)
    (idxPtr (Arg.var dstPtr) (Arg.imm 1) fun d1 => ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1b =>
    Expr.store (t := i64) (Arg.var ld1b) (Arg.var d1.fst)
    (idxPtr (Arg.var dstPtr) (Arg.imm 2) fun d2 => idxPtr (Arg.var srcPtr) (Arg.imm 2) fun s2 =>
    ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1c => Expr.call (as := [i64, i64, i64]) (bs := [])
      "bn_copy" (Arg.var d2.fst, Arg.var s2.fst, Arg.var ld1c, ()) fun _ => k))) Blocks.nil)
    fun Jt => ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1 =>
      cmp2 CmpOp.eq (Arg.var ld1) (Arg.imm 0) fun lz =>
      Expr.jnz (Arg.var lz.fst) (Expr.jump Jt.fst (Arg.imm 0, ()))
      (ldIdx (Arg.var srcPtr) (Arg.imm 0) fun ld0 => op2 (OpCode.xor i64) (Arg.var ld0)
        (Arg.imm 1) fun xr => Expr.jump Jt.fst (Arg.var xr.fst, ()))
private theorem sbn_neg_copy_group_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {srcPtr dstPtr : BitVec 64} {srcXs dstXs : List (BitVec 64)} {maxLimbs : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hsrcWf : sbnSlotWf srcXs 0 maxLimbs) (hdstLen : 2 + maxLimbs ≤ dstXs.length)
    (hm : (array64 srcPtr srcXs ⋆ array64 dstPtr dstXs ⋆ R) m)
    (hCont : ∀ dstNew m', dstNew.length = dstXs.length →
      (array64 srcPtr srcXs ⋆ array64 dstPtr dstNew ⋆ R) m' →
      sbnSlotWf dstNew 0 maxLimbs → decodeSbnAt dstNew 0 = -decodeSbnAt srcXs 0 →
      wp Γ Q X k m') :
    wp Γ Q X (sbnNegCopyGroupExpr srcPtr dstPtr
      (dstPtr + (0 : BitVec 64) * (8 : BitVec 64)) k) m := by
  have hsrcLen : 2 + maxLimbs ≤ srcXs.length := by simpa only [Nat.zero_add] using hsrcWf.1
  have hlenLe : (srcXs.getD 1 0#64).toNat ≤ maxLimbs := by
    simpa only [Nat.zero_add] using hsrcWf.2.2.1
  have hs0Lt : 0 < srcXs.length := lt0_ge2 (ge2_of_add2 hsrcLen)
  have hs1Lt : 1 < srcXs.length := lt1_ge2 (ge2_of_add2 hsrcLen)
  have hd0Lt : 0 < dstXs.length := lt0_ge2 (ge2_of_add2 hdstLen)
  have hmS : (array64 srcPtr srcXs ⋆ (array64 dstPtr dstXs ⋆ R)) m := by fperm hm
  refine wp_join_tup _ _ (fun p mT => mT = m ∧
    p.1 = if srcXs.getD 1 0#64 = 0#64 then 0#64 else srcXs.getD 0 0#64 ^^^ 1#64) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ mT ⟨hmT, hng⟩; subst mT
    have hmD : (array64 dstPtr dstXs ⋆ (array64 srcPtr srcXs ⋆ R)) m := by fperm hm
    refine wp_store_u64_imm 0 hmD hd0Lt fun m1 hm1 => ?_
    fsteps_straight
    have hm1S : (array64 srcPtr srcXs ⋆ (array64 dstPtr (dstXs.set 0 ng) ⋆ R)) m1 := by fperm hm1
    refine wp_load_u64_imm 1 hm1S hs1Lt ?_
    have hm1D : (array64 dstPtr (dstXs.set 0 ng) ⋆ (array64 srcPtr srcXs ⋆ R)) m1 := by fperm hm1S
    refine wp_store_u64_imm 1 hm1D
      (by rw [List.length_set]; exact lt1_ge2 (ge2_of_add2 hdstLen)) fun m2 hm2 => ?_
    fsteps_straight
    have hm2S : (array64 srcPtr srcXs ⋆
      (array64 dstPtr ((dstXs.set 0 ng).set 1 (srcXs.getD 1 0#64)) ⋆ R)) m2 := by fperm hm2
    refine wp_load_u64_imm 1 hm2S hs1Lt ?_
    have hd2Eq : (dstXs.set 0 ng).set 1 (srcXs.getD 1 0#64) =
        ng :: srcXs.getD 1 0#64 :: dstXs.drop 2 := list_set01_eq dstXs ng _ (ge2_of_add2 hdstLen)
    have hm2Sp : (array64 (dstPtr + 16#64) (dstXs.drop 2) ⋆
      array64 (srcPtr + 16#64) (srcXs.drop 2) ⋆
        (array64 dstPtr [ng, srcXs.getD 1 0#64] ⋆ array64 srcPtr (srcXs.take 2) ⋆ R)) m2 := by
      rw [hd2Eq, ← sbnSlot_join2 dstPtr _ _ (dstXs.drop 2),
        sbnSlot_split2 srcPtr srcXs (ge2_of_add2 hsrcLen)] at hm2S; fperm hm2S
    clear hm2S hm2 hm1D hm1S hm1 hmD hmS hm; apply wp_call_of_spec; apply hCopy
    dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
    refine ⟨dstXs.drop 2, srcXs.drop 2, array64 dstPtr [ng, srcXs.getD 1 0#64] ⋆
        array64 srcPtr (srcXs.take 2) ⋆ R,
      by rw [List.length_drop]; exact Nat.le_trans hlenLe (Nat.le_sub_of_add_le' hdstLen),
      by rw [List.length_drop]; exact Nat.le_trans hlenLe (Nat.le_sub_of_add_le' hsrcLen),
      hm2Sp, fun m3 hm3 => ?_⟩
    let body' := (srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
      (dstXs.drop 2).drop (srcXs.getD 1 0#64).toNat
    let dstNew := ng :: srcXs.getD 1 0#64 :: body'
    rcases sbnSlotWf_neg_copy srcXs dstXs maxLimbs hsrcWf hdstLen with ⟨hLen, hWf, hDec⟩
    have hEq : dstNew = (if srcXs.getD 1 0#64 = 0#64 then 0#64
        else srcXs.getD 0 0#64 ^^^ 1#64) :: srcXs.getD 1 0#64 :: body' := by
      dsimp only [dstNew]; change ng = _ at hng; rw [hng]
    have hm3Re : (array64 srcPtr srcXs ⋆ array64 dstPtr dstNew ⋆ R) m3 := by
      have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
      dsimp only [lift2, Arg.val] at hm3; rw [h16] at hm3
      have h1 : (((array64 srcPtr (srcXs.take 2) ⋆ array64 (srcPtr + 16#64) (srcXs.drop 2)) ⋆
          (array64 dstPtr [ng, srcXs.getD 1 0#64] ⋆ array64 (dstPtr + 16#64) body')) ⋆ R) m3 :=
        by fperm hm3
      rw [← sbnSlot_split2 srcPtr srcXs (ge2_of_add2 hsrcLen),
        sbnSlot_join2 dstPtr _ _ body'] at h1; fperm h1
    exact hCont dstNew m3 (hEq ▸ hLen) hm3Re (hEq ▸ hWf) (hEq ▸ hDec)
  · intro Jt hJt; refine wp_ldIdx_imm 1 hmS hs1Lt ?_
    unfold cmp2; fguard => hz hne
    · fsteps_straight; exact hJt (0#64, ()) m ⟨rfl, by simp only [hz, ↓reduceIte]⟩
    · refine wp_ldIdx_imm 0 hmS hs0Lt ?_
      fsteps_straight
      exact hJt (srcXs.getD 0 0#64 ^^^ 1#64, ()) m ⟨rfl, by simp only [hne, ↓reduceIte]⟩
private theorem lia_branch_bn_zero_slot {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vsP v : BitVec 64} {sl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jv : Cont [i64]} (hsl : 2 ≤ sl.length) (hm : (array64 vsP sl ⋆ R) m)
    (hK : ∀ m', (array64 vsP ((sl.set 0 0#64).set 1 0#64) ⋆ R) m' → Jv (v + 1#64, ()) m') :
    wp Γ Q X (stIdx (Arg.var vsP) (Arg.imm 0) (Arg.imm 0)
      (stIdx (Arg.var vsP) (Arg.imm 1) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var v) (Arg.imm 1) fun pvN =>
        Expr.jump Jv (Arg.var pvN.fst, ())))) m := by
  refine wp_stIdx_imm 0 hm (lt0_ge2 hsl) fun m1 hm1 => ?_
  refine wp_stIdx_imm 1 hm1 (by rw [List.length_set]; exact lt1_ge2 hsl) fun m2 hm2 => ?_
  fsteps_straight; exact hK m2 hm2
private theorem lia_bn_store3_one {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} (hxs : 3 ≤ xs.length) (hm : (array64 p xs ⋆ R) m)
    (hK : ∀ xs' m', xs' = ((xs.set 0 0#64).set 1 1#64).set 2 1#64 → xs'.length = xs.length →
      (array64 p xs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (stIdx (Arg.var p) (Arg.imm 0) (Arg.imm 0)
      (stIdx (Arg.var p) (Arg.imm 1) (Arg.imm 1)
      (stIdx (Arg.var p) (Arg.imm 2) (Arg.imm 1) k))) m := by
  have h2 : 2 ≤ xs.length := Nat.le_trans (d_true rfl) hxs
  refine wp_stIdx_imm 0 hm (lt0_ge2 h2) fun m1 hm1 => ?_
  refine wp_stIdx_imm 1 hm1 (by rw [List.length_set]; exact lt1_ge2 h2) fun m2 hm2 => ?_
  refine wp_stIdx_imm 2 hm2 (by rw [List.length_set, List.length_set]; exact lt2_ge3 hxs)
    fun m3 hm3 => hK _ m3 rfl (by rw [List.length_set, List.length_set, List.length_set]) hm3
private theorem lia_bn_pop_cert_word {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert cwords mPtr : BitVec 64} {cs ms0 ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58) (hmsLen : ms.length = 16)
    (hmsSame : ∀ j, j < 16 → j ≠ 10 → ms.getD j 0#64 = ms0.getD j 0#64)
    (hm : (array64 cert cs ⋆ array64 mPtr ms ⋆ R) m) (hFail : Q (0#64, ()) m)
    (hCont : ∀ (hoffLt : (ms.getD 10 0#64).toNat < cs.length) (ms1 : List (BitVec 64))
      (m1 : Mem 64), ms1 = ms.set 10 (ms.getD 10 0#64 + 1#64) → ms1.length = 16 →
      (∀ j, j < 16 → j ≠ 10 → ms1.getD j 0#64 = ms0.getD j 0#64) →
      (ms1.getD 10 0#64).toNat = (ms.getD 10 0#64).toNat + 1 →
      (array64 cert cs ⋆ array64 mPtr ms1 ⋆ R) m1 →
      wp Γ Q X (k (cs[(ms.getD 10 0#64).toNat]'hoffLt)) m1) :
    wp Γ Q X (ldIdx (Arg.var mPtr) (Arg.imm 10) fun curOff =>
      failIf CmpOp.uge (Arg.var curOff) (Arg.var cwords)
        (ldIdx (Arg.var cert) (Arg.var curOff) fun w =>
          idxPtr (Arg.var mPtr) (Arg.imm 10) fun m10p =>
            op2 (OpCode.add i64) (Arg.var curOff) (Arg.imm 1) fun offN =>
              Expr.store (t := i64) (Arg.var offN.fst) (Arg.var m10p.fst) (k w))) m := by
  have hmM : (array64 mPtr ms ⋆ (array64 cert cs ⋆ R)) m := by fperm hm
  have hmC : (array64 cert cs ⋆ (array64 mPtr ms ⋆ R)) m := by fperm hm
  refine wp_ldIdx_imm 10 hmM (hmsLen ▸ d_true rfl) ?_
  unfold failIf cmp2; fguard_ok hFail => hoffLt0
  have hoffLt : (ms.getD 10 0#64).toNat < cs.length := hcw ▸ hoffLt0
  unfold ldIdx idxPtr op2; fsteps_straight
  refine wp_load_u64_addr hmC (by dsimp only; rw [bv64_mul8_eq]) hoffLt ?_
  fsteps_straight
  refine wp_store_u64_imm 10 hmM (hmsLen ▸ d_true rfl) fun m1 hm1 => ?_
  have hms1Len : (ms.set 10 (ms.getD 10 0#64 + 1#64)).length = 16 :=
    (List.length_set ..).trans hmsLen
  have hms1Same : ∀ j, j < 16 → j ≠ 10 →
      (ms.set 10 (ms.getD 10 0#64 + 1#64)).getD j 0#64 = ms0.getD j 0#64 := fun j hj hne => by
    rw [getD0_set_ne _ _ _ _ hne]; exact hmsSame j hj hne
  have hms1Off : ((ms.set 10 (ms.getD 10 0#64 + 1#64)).getD 10 0#64).toNat =
      (ms.getD 10 0#64).toNat + 1 := by
    rw [getD0_set_self _ _ _ (hmsLen ▸ d_true rfl)]
    exact bv64_add1_toNat _ (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hoffLt) hcsLt)
      (d_true rfl))
  exact hCont hoffLt _ m1 rfl hms1Len hms1Same hms1Off (by fperm hm1)
private theorem lia_branch_bn_copy_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vsP tmp3Ptr v0 : BitVec 64} {vsSl t3' : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {k : Tup Val [i64] → Tup Val [i64] → BitVec 64 → Expr Val Cont [i64]}
    (hvs : 2 ≤ vsSl.length) (ht3 : 2 ≤ t3'.length) (hv0 : v0 = t3'.getD 0 0#64)
    (hm3 : (array64 vsP vsSl ⋆ array64 tmp3Ptr t3' ⋆ R) m3)
    (hK : ∀ m5, (array64 vsP (t3'.getD 0 0#64 :: t3'.getD 1 0#64 :: vsSl.drop 2) ⋆ array64 tmp3Ptr
        t3' ⋆ R) m5 → wp Γ Q X (k (vsP + (2 : BitVec 64) * (8 : BitVec 64), ())
        (tmp3Ptr + (2 : BitVec 64) * (8 : BitVec 64), ()) (t3'.getD 1 0#64)) m5) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v0) (Arg.var (vsP + (0 : BitVec 64) *
        (8 : BitVec 64), ()).fst) (idxPtr (Arg.var vsP) (Arg.imm 1) fun vs1 =>
      ldIdx (Arg.var tmp3Ptr) (Arg.imm 1) fun ld31 => Expr.store (t := i64) (Arg.var ld31)
        (Arg.var vs1.fst) (idxPtr (Arg.var vsP) (Arg.imm 2) fun vs2 => idxPtr (Arg.var tmp3Ptr)
        (Arg.imm 2) fun t32 => ldIdx (Arg.var tmp3Ptr) (Arg.imm 1) fun ld31b =>
      k vs2 t32 ld31b))) m3 := by
  subst hv0; have hm3V : (array64 vsP vsSl ⋆ (array64 tmp3Ptr t3' ⋆ R)) m3 := by fperm hm3
  refine wp_store_u64_imm 0 hm3V (lt0_ge2 hvs) fun m4 hm4 => ?_
  fsteps_straight
  have hm4T : (array64 tmp3Ptr t3' ⋆ (array64 vsP (vsSl.set 0 (t3'.getD 0 0#64)) ⋆ R)) m4 :=
    by fperm hm4
  refine wp_load_u64_imm 1 hm4T (lt1_ge2 ht3) ?_
  refine wp_store_u64_imm 1 hm4 (by rw [List.length_set]; exact lt1_ge2 hvs) fun m5 hm5 => ?_
  fsteps_straight
  have hm5T : (array64 tmp3Ptr t3' ⋆
      (array64 vsP ((vsSl.set 0 (t3'.getD 0 0#64)).set 1 (t3'.getD 1 0#64)) ⋆ R)) m5 := by fperm hm5
  refine wp_load_u64_imm 1 hm5T (lt1_ge2 ht3) ?_
  rw [list_set01_eq vsSl _ _ hvs] at hm5; exact hK m5 (by fperm hm5)

/-! ## 2. `lia_branch_bn` Loop & Push Helpers + WP Proof -/

private def ZeroPureInv (fs0 fsV : List (BitVec 64)) (nVars nFacts maxLimbs ss fstr v : Nat) :
    Prop :=
  fsV.length = fs0.length ∧ v ≤ nVars ∧
    (∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) ∧
    (∀ i, i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) ∧
    fsV.getD (nFacts * fstr) 0#64 = 0#64 ∧ sbnSlotWf fsV (nFacts * fstr + 1) maxLimbs ∧
    sbnSlotWf fsV (nFacts * fstr + 1 + ss) maxLimbs ∧
    ∀ u, u < v → sbnSlotWf fsV (nFacts * fstr + 1 + (2 + u) * ss) maxLimbs
private def TermPureInv (cs ms0 msJ fs0 fsJ t0J t1J t3J : List (BitVec 64))
    (nVars nFacts maxLimbs ss fstr tstr j kVal : Nat) : Prop :=
  msJ.length = 16 ∧ fsJ.length = fs0.length ∧ t0J.length = tstr ∧ t1J.length = tstr ∧
    t3J.length = tstr ∧ j ≤ kVal ∧
    (∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms0.getD k 0#64) ∧
    (ms0.getD 10 0#64).toNat ≤ (msJ.getD 10 0#64).toNat ∧
    (msJ.getD 10 0#64).toNat ≤ cs.length ∧
    (∀ i, i < nFacts → bnFactSlotsWf fsJ nVars maxLimbs ss fstr i) ∧
    (∀ i, i < nFacts → decodeBnFact fsJ nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) ∧
    fsJ.getD (nFacts * fstr) 0#64 = 0#64 ∧ bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts
private def NegPureInv (fsJ bs0 bs2 : List (BitVec 64))
    (nVars nFacts sp maxLimbs ss fstr v2 : Nat) (nfBv : BitVec 64) : Prop :=
  bs2.length = bs0.length ∧ v2 ≤ nVars ∧
    (∀ j, j < sp → bnFrameSlotsWf bs2 nVars maxLimbs ss fstr j) ∧
    (∀ j, j < sp → decodeBnFrame bs2 nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) ∧
    bs2.getD (sp * (fstr + 1)) 0#64 = nfBv ∧ bs2.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 ∧
    sbnSlotWf bs2 (sp * (fstr + 1) + 2) maxLimbs ∧
    sbnSlotWf bs2 (sp * (fstr + 1) + 2 + ss) maxLimbs ∧
    decodeSbnAt bs2 (sp * (fstr + 1) + 2 + ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1 ∧
    ∀ u, u < v2 → sbnSlotWf bs2 (sp * (fstr + 1) + 2 + (2 + u) * ss) maxLimbs ∧
      decodeSbnAt bs2 (sp * (fstr + 1) + 2 + (2 + u) * ss) =
        -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)

private theorem lia_branch_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs0 fs4 : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {nVars nFacts maxFacts maxLimbs ss fstr : Nat} {nVarsBv dstBv ssBv : BitVec 64}
    {exitExpr : Expr Val Cont [i64]} (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (_hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hfs0Len : fs0.length = maxFacts * fstr) (hfs4Len : fs4.length = fs0.length)
    (hfs4PreWf : ∀ i, i < nFacts → bnFactSlotsWf fs4 nVars maxLimbs ss fstr i)
    (hfs4PreDec : ∀ i, i < nFacts → decodeBnFact fs4 nVars ss fstr i = decodeBnFact fs0 nVars ss
      fstr i) (hk0 : fs4.getD (nFacts * fstr) 0#64 = 0#64)
    (hdWf : sbnSlotWf fs4 (nFacts * fstr + 1) maxLimbs)
    (hcWf : sbnSlotWf fs4 (nFacts * fstr + 1 + ss) maxLimbs) (hm4 : (array64 facts fs4 ⋆ R) m4)
    (hExit : ∀ fsV mV, fsV.length = fs0.length → (array64 facts fsV ⋆ R) mV →
      (∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) →
      (∀ i, i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) →
      fsV.getD (nFacts * fstr) 0#64 = 0#64 → bnFactSlotsWf fsV nVars maxLimbs ss fstr nFacts →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X (brZeroLoopSlice facts nVarsBv ssBv dstBv exitExpr) m4 := by
  unfold brZeroLoopSlice
  refine bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe (d_true rfl) hml64 hssEq
    hfstrEq fun hssHi _ hmaxBnd _ _ => ?_
  have hdstBnd : nFacts * fstr + fstr ≤ fs0.length := by
    rw [hfs0Len]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun p mV =>
    ∃ fsV : List (BitVec 64), (array64 facts fsV ⋆ R) mV ∧
      ZeroPureInv fs0 fsV nVars nFacts maxLimbs ss fstr p.1.toNat
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v (fun Jv hJv => hJv (0#64, ()) m4
    ⟨fs4, hm4, hfs4Len, Nat.zero_le _, hfs4PreWf, hfs4PreDec, hk0, hdWf, hcWf,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hmV, hP⟩ hVRec
  have hfsVLen := hP.1; have hvLe := hP.2.1; have hVWf := hP.2.2.1; have hVDec := hP.2.2.2.1
  have hP2 := and_drop4 hP; have hVk := hP2.1; have hVd := hP2.2.1
  have hVc := hP2.2.2.1; have hVC := hP2.2.2.2; clear hP hP2
  dsimp only [Blocks.get, id_eq]; fguard => hvLt0 hvGe0
  · have hvLt : v.toNat < nVars := hnvEq ▸ hvLt0
    let slotOff := nFacts * fstr + 1 + (2 + v.toNat) * ss
    refine bn_slot_arith hssEq hfstrEq hmaxBnd hnfLt (hfsVLen.symm ▸ hdstBnd) hvLt
      fun hslotBnd _ h8Lt hnfLtOff hdivLe hcLe => ?_
    have h2vSs := mul_2add_ss_toNat v ssBv ss (Nat.le_trans hvLe hnvLe) hssHi hssBv
    have hvsAddr := ptr_off_add3 facts dstBv (1 : BitVec 64) (((2 : BitVec 64) + v) * ssBv)
      (nFacts * fstr) 1 ((2 + v.toNat) * ss) hdstEq rfl h2vSs h8Lt
    let sl := (fsV.drop slotOff).take ss; have hslLen : sl.length = ss := take_drop_len hslotBnd
    have hmSl : (array64 (facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
        ((2 : BitVec 64) + v) * ssBv * (8 : BitVec 64)) sl ⋆ (array64 facts (fsV.take slotOff) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (slotOff + ss))) (fsV.drop (slotOff + ss)) ⋆ R))
        mV := by rw [hvsAddr]; exact sep_slice_out hslotBnd hmV
    clear hmV; fsteps_straight
    refine lia_branch_bn_zero_slot (hslLen.symm ▸ hssEq ▸ Nat.le_add_left 2 maxLimbs) hmSl
      fun m2 hm2 => ?_
    let sl2 := (sl.set 0 0#64).set 1 0#64
    have hsl2 : sl2.length = ss := (List.length_set ..).trans ((List.length_set ..).trans hslLen)
    let fs' := fsV.take slotOff ++ sl2 ++ fsV.drop (slotOff + ss)
    have hfs'Len : fs'.length = fs0.length :=
      (list_splice_length fsV sl2 slotOff ss hslotBnd hsl2).trans hfsVLen
    have hm2Re : (array64 facts fs' ⋆ R) m2 :=
      by rw [hvsAddr] at hm2; exact sep_slice_in hslotBnd hsl2 hm2
    have hwfSl2 : sbnSlotWf sl2 0 maxLimbs :=
      (sbnSlotWf_zero_write sl maxLimbs
        (hslLen.symm ▸ hssEq ▸ Nat.add_comm maxLimbs 2 ▸ Nat.le_refl _)).1
    have hKeep := bnFact_splice_keep fs0 fsV sl2 nVars maxLimbs ss fstr nFacts slotOff ss
      hssEq hfstrEq hslotBnd hsl2 (Nat.le_of_lt hnfLtOff) hVWf hVDec
    have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
      bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hvLt) hnvLe)
        (by decide))
    refine hVRec (v + 1#64, ()) m2 (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      ⟨fs', hm2Re, hfs'Len, hv1 ▸ hvLt, hKeep.1, hKeep.2,
      by rw [list_splice_getD_lt fsV sl2 slotOff ss (nFacts * fstr) hslotBnd hnfLtOff]; exact hVk,
      sbnSlotWf_splice_disjoint fsV sl2 slotOff ss (nFacts * fstr + 1) maxLimbs hslotBnd hsl2
        (Or.inl hdivLe) hVd,
      sbnSlotWf_splice_disjoint fsV sl2 slotOff ss (nFacts * fstr + 1 + ss) maxLimbs hslotBnd hsl2
        (Or.inl hcLe) hVc,
      fun u hu => ?_⟩
    have hu' : u < v.toNat + 1 := hv1 ▸ hu
    by_cases heq : u = v.toNat
    · subst heq; exact sbnSlotWf_splice_self fsV sl2 slotOff maxLimbs ss hssEq hslotBnd hsl2 hwfSl2
    · exact sbnSlotWf_splice_disjoint fsV sl2 slotOff ss _ maxLimbs hslotBnd hsl2
        (slot_disj (nFacts * fstr + 1) (2 + u) (2 + v.toNat) maxLimbs ss hssEq (fun h =>
          heq (Nat.add_left_cancel h)))
        (hVC u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq))
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (hnvEq ▸ hvGe0)
    refine hExit fsV mV hfsVLen hmV hVWf hVDec hVk (fun k hk => ?_)
    match k with
    | 0 => simpa using hVd
    | 1 => simpa [Nat.one_mul] using hVc
    | u + 2 => rw [Nat.add_comm u 2]; exact hVC u (hvEq.symm ▸ Nat.lt_of_add_lt_add_right hk)
private theorem lia_branch_bn_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {cert cwords mPtr facts tmp0Ptr tmp1Ptr tmp3Ptr : BitVec 64}
    {cs ms0 ms2 fs0 fsV t0 t1 t3 : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts maxFacts maxLimbs ss fstr tstr : Nat}
    {nVarsBv maxLimbsBv dstBv ssBv kVal : BitVec 64} {exitExpr : Expr Val Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58) (hms2Len : ms2.length = 16)
    (hms2Same : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hoff0Le : (ms0.getD 10 0#64).toNat ≤ (ms2.getD 10 0#64).toNat)
    (hoff2Le : (ms2.getD 10 0#64).toNat ≤ cs.length)
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hmlBv : maxLimbsBv.toNat = maxLimbs) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hfs0Len : fs0.length = maxFacts * fstr) (hfsVLen : fsV.length = fs0.length)
    (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132) (ht0Len : t0.length = tstr)
    (ht1Len : t1.length = tstr) (ht3Len : t3.length = tstr)
    (hVPreWf : ∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) (hVPreDec : ∀ i,
      i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i)
    (hVk : fsV.getD (nFacts * fstr) 0#64 = 0#64)
    (hVNewWf : bnFactSlotsWf fsV nVars maxLimbs ss fstr nFacts) (hmV : (array64 cert cs ⋆
      array64 mPtr ms2 ⋆ array64 facts fsV ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
      array64 tmp3Ptr t3 ⋆ R) mV)
    (hFail : ∀ ms' fs' t0' t1' t3' m', ms'.length = 16 → fs'.length = fs0.length →
      t0'.length = tstr → t1'.length = tstr → t3'.length = tstr →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp0Ptr t0' ⋆
        array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ msJ fsJ t0J t1J t3J mJ, msJ.length = 16 → fsJ.length = fs0.length →
      t0J.length = tstr → t1J.length = tstr → t3J.length = tstr →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆
        array64 tmp1Ptr t1J ⋆ array64 tmp3Ptr t3J ⋆ R) mJ →
      (∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms0.getD k 0#64) →
      (ms0.getD 10 0#64).toNat ≤ (msJ.getD 10 0#64).toNat →
      (msJ.getD 10 0#64).toNat ≤ cs.length →
      (∀ i, i < nFacts → bnFactSlotsWf fsJ nVars maxLimbs ss fstr i) →
      (∀ i, i < nFacts → decodeBnFact fsJ nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) →
      fsJ.getD (nFacts * fstr) 0#64 = 0#64 →
      bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts → wp Γ Q X exitExpr mJ) :
    wp Γ Q X (brTermLoopSlice cert cwords mPtr facts tmp0Ptr nVarsBv maxLimbsBv ssBv
      tmp1Ptr tmp3Ptr dstBv kVal exitExpr) mV := by
  unfold brTermLoopSlice
  refine bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe (d_true rfl) hml64 hssEq
    hfstrEq fun hssHi _ hmaxBnd _ _ => ?_
  have hdstBnd : nFacts * fstr + fstr ≤ fs0.length := by
    rw [hfs0Len]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  let I_j : BitVec 64 × PUnit → Mem 64 → Prop := fun p mJ =>
    ∃ (msJ fsJ t0J t1J t3J : List (BitVec 64)),
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆
        array64 tmp1Ptr t1J ⋆ array64 tmp3Ptr t3J ⋆ R) mJ ∧
      TermPureInv cs ms0 msJ fs0 fsJ t0J t1J t3J nVars nFacts maxLimbs ss fstr tstr p.1.toNat
        kVal.toNat
  refine wp_while_record_mem id (fun p => kVal.toNat - p.1.toNat) I_j (fun Jj hJj => hJj
    (0#64, ()) mV ⟨ms2, fsV, t0, t1, t3, hmV, hms2Len, hfsVLen, ht0Len, ht1Len, ht3Len,
      Nat.zero_le _, hms2Same, hoff0Le, hoff2Le, hVPreWf, hVPreDec, hVk, hVNewWf⟩) ?_
  rintro Jj ⟨j, ⟨⟩⟩ mJ ⟨msJ, fsJ, t0J, t1J, t3J, hmJ, hP⟩ hJRec
  have hmsJLen := hP.1; have hfsJLen := hP.2.1; have ht0JLen := hP.2.2.1; have ht1JLen := hP.2.2.2.1
  have hP2 := and_drop4 hP; have ht3JLen := hP2.1; have hjLe := hP2.2.1
  have hmsJSame := hP2.2.2.1; have hoff0J := hP2.2.2.2.1
  have hP3 := and_drop4 hP2; have hoffJLe := hP3.1; have hJPreWf := hP3.2.1
  have hJPreDec := hP3.2.2.1; have hJk := hP3.2.2.2.1; have hJNewWf := hP3.2.2.2.2
  clear hP hP2 hP3
  dsimp only [Blocks.get, id_eq]; fguard => hjLt _
  · refine lia_bn_pop_cert_word (ms0 := ms0)
      (R := array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆ array64 tmp1Ptr t1J ⋆ array64 tmp3Ptr t3J ⋆ R)
      hcw hcsLt hmsJLen hmsJSame (s7_12 hmJ)
      (hFail msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JLen ht1JLen ht3JLen hmJ) ?_
    intro hoffLt ms1 m1 hms1Eq hms1 hms1Same hms1Off hm1
    let vr := cs[(msJ.getD 10 0#64).toNat]'hoffLt
    change wp Γ Q X (failIf CmpOp.uge (Arg.var vr) (Arg.var nVarsBv) _) m1
    unfold failIf cmp2
    fguard_ok (hFail ms1 fsJ t0J t1J t3J m1 hms1 hfsJLen ht0JLen ht1JLen ht3JLen (s7_f12 hm1)) =>
      hvrLt0
    have hvrLt : vr.toNat < nVars := hnvEq ▸ hvrLt0
    have hss2 : maxLimbs + 2 ≤ tstr := hssEq ▸ htstrLo
    apply wp_call_of_spec; apply hRead
    dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
    refine ⟨cs, ms1, t1J, array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆ array64 tmp3Ptr t3J ⋆ R,
      hcw, hcsLt, hms1, hms1Off ▸ hoffLt, hmlBv.symm ▸ hml1, hmlBv.symm ▸ hml64,
      hmlBv.symm ▸ ht1JLen.symm ▸ hss2, ht1JLen.symm ▸ Nat.lt_of_le_of_lt htstrHi (by decide),
      s7_12e hm1, ?_⟩
    intro r1 ms2' t1' m2 hr1 hms2'Len ht1'Len hm2 hok1
    fguard_ok (hFail ms2' fsJ t0J t1' t3J m2 hms2'Len hfsJLen ht0JLen
      (ht1'Len.trans ht1JLen) ht3JLen (s7_f12e hm2)) => hr1Ne
    rcases hok1 (hr1.resolve_left hr1Ne) with ⟨hms2'Same, hms2'OffGt, hms2'OffLe, ht1'Wf⟩
    rw [hmlBv] at ht1'Wf
    let slotOff := nFacts * fstr + 1 + (2 + vr.toNat) * ss
    refine bn_slot_arith hssEq hfstrEq hmaxBnd hnfLt (hfsJLen.symm ▸ hdstBnd) hvrLt
      fun hslotBnd _ h8Lt hnfLtOff _ _ => ?_
    have h2vrSs :=
      mul_2add_ss_toNat vr ssBv ss (Nat.le_of_lt (Nat.lt_of_lt_of_le hvrLt hnvLe)) hssHi hssBv
    let vsPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + vr) * ssBv * (8 : BitVec 64)
    have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * slotOff) :=
      ptr_off_add3 facts dstBv (1 : BitVec 64) (((2 : BitVec 64) + vr) * ssBv)
        (nFacts * fstr) 1 ((2 + vr.toNat) * ss) hdstEq rfl h2vrSs h8Lt
    let vsSl := (fsJ.drop slotOff).take ss
    have hvsSlLen : vsSl.length = ss := take_drop_len hslotBnd
    have hvsWf : sbnSlotWf vsSl 0 maxLimbs := sbnSlotWf_slice_of fsJ slotOff maxLimbs ss
      hssEq hslotBnd (hJNewWf (2 + vr.toNat)
        (Nat.add_comm 2 vr.toNat ▸ Nat.add_lt_add_right hvrLt 2))
    have hm2Sl : (array64 vsPtr vsSl ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3J ⋆
        array64 tmp0Ptr t0J ⋆ (sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
        array64 mPtr ms2' ⋆ R)) m2 :=
      s7_ta (sep_slice_out_at (m := m2) (sl := vsSl) hslotBnd hvsAddr (s7_e3 hm2))
    clear hm2; fsteps_straight; apply wp_call_of_spec; apply hAddS
    dsimp only [sbnAddSignedSpec, vals, Tup.map]; simp only [arg_val_var]
    have hssLt : ss < 2 ^ 58 := Nat.lt_of_le_of_lt hssHi (by decide)
    have htstrLt : tstr < 2 ^ 58 := Nat.lt_of_le_of_lt htstrHi (by decide)
    refine ⟨vsSl, t1', t3J, t0J, sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
      array64 mPtr ms2' ⋆ R, hmlBv.symm ▸ hml1, hmlBv.symm ▸ hml64,
      hmlBv.symm ▸ hvsWf, hmlBv.symm ▸ ht1'Wf,
      hmlBv.symm ▸ ht3JLen.symm ▸ hss2,
        hmlBv.symm ▸ ht0JLen.symm ▸ Nat.le_trans (Nat.le_succ _) hss2,
      hvsSlLen.symm ▸ hssLt, (ht1'Len.trans ht1JLen).symm ▸ htstrLt,
      ht3JLen.symm ▸ htstrLt, ht0JLen.symm ▸ htstrLt, hm2Sl, ?_⟩
    intro r2 t3' t0' m3 hr2 ht3'Len ht0'Len hm3 hok2
    have hFail3 : Q (0#64, ()) m3 :=
      hFail ms2' fsJ t0' t1' t3' m3 hms2'Len hfsJLen (ht0'Len.trans ht0JLen)
        (ht1'Len.trans ht1JLen) (ht3'Len.trans ht3JLen)
        (s7_f3 (sep_slice_back_at (m := m3) (sl := vsSl) hslotBnd hvsAddr (s7_tb hm3)))
    fguard_ok hFail3 => hr2Ne
    rcases hok2 (hr2.resolve_left hr2Ne) with ⟨ht3'Wf, _⟩; rw [hmlBv] at ht3'Wf
    let FR := sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
      array64 mPtr ms2' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ R
    fsteps_straight
    have hm3T3 : (array64 tmp3Ptr t3' ⋆ (array64 vsPtr vsSl ⋆ FR)) m3 := s7_t3 hm3
    have ht3Ge2 : 2 ≤ t3'.length :=
      Nat.le_trans (Nat.le_add_left 2 maxLimbs) ((ht3'Len.trans ht3JLen).symm ▸ hss2)
    have hvsGe2 : 2 ≤ vsSl.length := hvsSlLen.symm ▸ hssEq ▸ Nat.le_add_left 2 maxLimbs
    refine wp_load_u64_imm 0 hm3T3 (lt0_ge2 ht3Ge2) ?_
    refine lia_branch_bn_copy_hdr (vsP := vsPtr) (tmp3Ptr := tmp3Ptr)
      (vsSl := vsSl) (t3' := t3') (m3 := m3) (R := FR) hvsGe2 ht3Ge2 rfl
      (s3_u (s3_sw hm3T3)) fun m5 hm5 => ?_
    have hm5Sp : (array64 (vsPtr + (2 : BitVec 64) * (8 : BitVec 64)) (vsSl.drop 2) ⋆
        array64 (tmp3Ptr + (2 : BitVec 64) * (8 : BitVec 64)) (t3'.drop 2) ⋆
        (array64 vsPtr [t3'.getD 0 0#64, t3'.getD 1 0#64] ⋆
        array64 tmp3Ptr (t3'.take 2) ⋆ FR)) m5 := by
      have h1 := hm5
      rw [← sbnSlot_join2 vsPtr _ _ (vsSl.drop 2), sbnSlot_split2 tmp3Ptr t3' ht3Ge2] at h1
      rw [show (2 : BitVec 64) * 8 = 16#64 from rfl]; exact s_pi h1
    clear hm5 hm3T3 hm3; have ht3'LenLe : (t3'.getD 1 0#64).toNat ≤ maxLimbs := by
      simpa only [Nat.zero_add] using ht3'Wf.2.2.1
    apply wp_call_of_spec; apply hCopy
    dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
    refine ⟨vsSl.drop 2, t3'.drop 2, array64 vsPtr [t3'.getD 0 0#64, t3'.getD 1 0#64] ⋆
        array64 tmp3Ptr (t3'.take 2) ⋆ FR,
      by rw [List.length_drop, hvsSlLen, hssEq, Nat.add_sub_cancel]; exact ht3'LenLe,
      by
        rw [List.length_drop]
        exact Nat.le_trans ht3'LenLe (Nat.le_sub_of_add_le ((ht3'Len.trans ht3JLen).symm ▸ hss2)),
      hm5Sp, ?_⟩
    intro m6 hm6
    let body' := (t3'.drop 2).take (t3'.getD 1 0#64).toNat ++
      (vsSl.drop 2).drop (t3'.getD 1 0#64).toNat
    let vsNew := t3'.getD 0 0#64 :: t3'.getD 1 0#64 :: body'
    rcases sbn_slot_copy_wf t3' vsSl maxLimbs hml64 ht3'Wf
      (hvsSlLen.symm ▸ hssEq ▸ Nat.le_refl _) with ⟨hvsNewLen0, hvsNewWf, _⟩
    have hvsNewLen : vsNew.length = ss := by dsimp only [vsNew, body']; rw [hvsNewLen0, hvsSlLen]
    let fs' := fsJ.take slotOff ++ vsNew ++ fsJ.drop (slotOff + ss)
    have hm6Re : (array64 cert cs ⋆ array64 mPtr ms2' ⋆ array64 facts fs' ⋆
        array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3' ⋆ R) m6 := by
      rw [show (2 : BitVec 64) * 8 = 16#64 from rfl] at hm6
      have h1 := s_po hm6
      rw [sbnSlot_join2 vsPtr _ _ body', ← sbnSlot_split2 tmp3Ptr t3' ht3Ge2] at h1
      exact s7_f3 (sep_slice_in_at (m := m6) hslotBnd hvsNewLen hvsAddr (s7_tr h1))
    have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
      bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjLt) kVal.isLt)
    clear hm6; fsteps_straight
    have hfs'Len : fs'.length = fs0.length :=
      (list_splice_length fsJ vsNew slotOff ss hslotBnd hvsNewLen).trans hfsJLen
    have hKeep := bnFact_splice_keep fs0 fsJ vsNew nVars maxLimbs ss fstr nFacts slotOff ss
      hssEq hfstrEq hslotBnd hvsNewLen (Nat.le_of_lt hnfLtOff) hJPreWf hJPreDec
    refine hJRec (j + 1#64, ()) m6 (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
      ⟨ms2', fs', t0', t1', t3', hm6Re, hms2'Len, hfs'Len, ht0'Len.trans ht0JLen,
      ht1'Len.trans ht1JLen, ht3'Len.trans ht3JLen, hj1 ▸ hjLt,
      fun k hk hne => (hms2'Same k hk hne).trans (hms1Same k hk hne),
      Nat.le_trans hoff0J (Nat.le_trans (hms1Off.symm ▸ Nat.le_succ _) (Nat.le_of_lt hms2'OffGt)),
      hms2'OffLe, hKeep.1, hKeep.2,
      by rw [list_splice_getD_lt fsJ vsNew slotOff ss (nFacts * fstr) hslotBnd hnfLtOff]; exact hJk,
      fun s hs => ?_⟩
    by_cases heq : s = 2 + vr.toNat
    · subst heq;
      exact sbnSlotWf_splice_self fsJ vsNew slotOff maxLimbs ss hssEq hslotBnd hvsNewLen hvsNewWf
    · exact sbnSlotWf_splice_disjoint fsJ vsNew slotOff ss _ maxLimbs hslotBnd hvsNewLen
        (slot_disj (nFacts * fstr + 1) s (2 + vr.toNat) maxLimbs ss hssEq heq) (hJNewWf s hs)
  · exact hExit msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JLen ht1JLen ht3JLen hmJ hmsJSame
      hoff0J hoffJLe hJPreWf hJPreDec hJk hJNewWf
private theorem lia_branch_bn_push_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {facts bstack tmp0Ptr tmp1Ptr oneSlotPtr cSlotPtr : BitVec 64}
    {fsJ bs t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr tstr : Nat}
    {nfBv spBv maxLimbsBv ssBv fstrBv : BitVec 64} {exitExpr : BitVec 64 → Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64)
    (hmlBv : maxLimbsBv.toNat = maxLimbs) (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hfstrBv : fstrBv.toNat = fstr)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096) (hspLt : sp < maxDepth)
    (hmdLe : maxDepth ≤ 256) (hspBv : spBv.toNat = sp)
    (hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * (nFacts * fstr + 1 + ss)))
    (hfsLen : fsJ.length = maxFacts * fstr) (hbsLen : bs.length = maxDepth * (fstr + 1))
    (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132) (ht0Len : t0.length = tstr)
    (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hBsPreWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hmJ : (array64 facts fsJ ⋆ array64 bstack bs ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
      array64 oneSlotPtr t2 ⋆ R) mJ) (hFail : ∀ bs' t0' t1' t2' m', bs'.length = bs.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → (array64 facts fsJ ⋆ array64
      bstack bs' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hExit : ∀ (bbaseBv : BitVec 64) (bs5 t0' t1' t2' : List (BitVec 64)) (m8 : Mem 64),
      bbaseBv.toNat = sp * (fstr + 1) → bs5.length = bs.length → t0'.length = tstr →
      t1'.length = tstr → t2'.length = tstr → (array64 facts fsJ ⋆ array64 bstack bs5 ⋆
        array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ R) m8 →
      (∀ j, j < sp → bnFrameSlotsWf bs5 nVars maxLimbs ss fstr j) →
      (∀ j, j < sp → decodeBnFrame bs5 nVars ss fstr j = decodeBnFrame bs nVars ss fstr j) →
      bs5.getD (sp * (fstr + 1)) 0#64 = nfBv → bs5.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 →
      sbnSlotWf bs5 (sp * (fstr + 1) + 2) maxLimbs →
      sbnSlotWf bs5 (sp * (fstr + 1) + 2 + ss) maxLimbs →
      decodeSbnAt bs5 (sp * (fstr + 1) + 2 + ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1 →
      wp Γ Q X (exitExpr bbaseBv) m8) :
    wp Γ Q X (brPushHdrSlice bstack tmp0Ptr nfBv spBv maxLimbsBv ssBv fstrBv
      tmp1Ptr oneSlotPtr cSlotPtr exitExpr) mJ := by
  unfold brPushHdrSlice
  refine bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq
    hfstrEq fun hssHi hfstrHi hmaxFBnd hmaxBBnd _ => ?_
  have hdstBnd : nFacts * fstr + fstr ≤ fsJ.length :=
    hfsLen.symm ▸ idx_mul_add_le nFacts maxFacts fstr hnfLt
  have hbbBnd : sp * (fstr + 1) + (fstr + 1) ≤ bs.length :=
    hbsLen.symm ▸ idx_mul_add_le sp maxDepth (fstr + 1) hspLt
  refine bn_rc_slot_arith hssEq hfstrEq hmaxBBnd hspLt hbbBnd
    fun hrcBnd0 hrc8Lt hspLtRc hsp1LtRc hdivLeRc hbbLt3 hdivBndRc => ?_
  have hbstrEq : (fstrBv + 1#64).toNat = fstr + 1 :=
    (bv64_add1_toNat fstrBv (hfstrBv.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hfstrHi 1)
      (by decide))).trans (by rw [hfstrBv])
  have hbbaseLt30 : sp * (fstr + 1) < 2 ^ 30 := nat_le_of_mul_lt hspLt hmaxBBnd
  have hbbaseEq : (spBv * (fstrBv + (1 : BitVec 64))).toNat = sp * (fstr + 1) := by
    rw [BitVec.toNat_mul, hspBv, show (fstrBv + (1 : BitVec 64)).toNat = fstr + 1 from hbstrEq,
      Nat.mod_eq_of_lt (Nat.lt_trans hbbaseLt30 (by decide))]
  have hbbLt64 : sp * (fstr + 1) + 3 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hbbaseLt30) 3) (by decide)
  have hmB : (array64 bstack bs ⋆ (array64 facts fsJ ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
      array64 oneSlotPtr t2 ⋆ R)) mJ := s6_2 hmJ
  fsteps_straight
  refine wp_store_u64_addr hmB (by dsimp only; rw [bv64_mul8_eq, hbbaseEq])
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hbbLt3) fun mb1 hmb1 => ?_
  fsteps_straight; refine wp_store_u64_k hmb1 1 hbbaseEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hbbLt64)
    (by rw [List.length_set]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hbbLt3)
    fun mb2 hmb2 => ?_
  fsteps_straight; refine wp_store_u64_k hmb2 2 hbbaseEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hbbLt64)
    (by
      rw [List.length_set, List.length_set]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hbbLt3) fun mb3 hmb3 => ?_
  fsteps_straight; refine wp_store_u64_k hmb3 3 hbbaseEq hbbLt64
    (by rw [List.length_set, List.length_set, List.length_set]; exact hbbLt3) fun mb4 hmb4 => ?_
  let bs4 := (((bs.set (sp * (fstr + 1)) nfBv).set (sp * (fstr + 1) + 1) 0#64).set
    (sp * (fstr + 1) + 2) 0#64).set (sp * (fstr + 1) + 3) 0#64
  refine getD0_set4_all bs (sp * (fstr + 1)) nfBv 0#64 0#64 0#64 hbbLt3
    fun hbs4Len hbs4Lt hbs4N hbs4K hbs4D0 hbs4D1 => ?_
  have hbs4Pre : ∀ j, j < sp → bnFrameSlotsWf bs4 nVars maxLimbs ss fstr j ∧
      decodeBnFrame bs4 nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := fun j hj =>
    let hb := hbs4Len.symm ▸ hbsLen.symm ▸ Nat.mul_le_mul_right (fstr + 1) (Nat.lt_trans hj hspLt)
    let heq : ∀ k,
      k < fstr + 1 → bs4.getD (j * (fstr + 1) + k) 0#64 = bs.getD (j * (fstr + 1) + k) 0#64 :=
      fun k hk => hbs4Lt _ (nat_mul_add_lt hj hk)
    ⟨bnFrameSlotsWf_of_eq_region bs bs4 nVars maxLimbs ss fstr j hssEq hfstrEq hb heq
      (hBsPreWf j hj),
     decodeBnFrame_of_eq_region bs bs4 nVars maxLimbs ss fstr j hssEq hfstrEq hb heq
       (hBsPreWf j hj)⟩
  have hbs4DivWf : sbnSlotWf bs4 (sp * (fstr + 1) + 2) maxLimbs :=
    sbnSlotWf_of_zero_hdr bs4 (sp * (fstr + 1) + 2) maxLimbs
      (hbs4Len.symm ▸ hdivBndRc) hbs4D0 hbs4D1
  let cOff := nFacts * fstr + 1 + ss
  refine bn_c_slot_arith hssEq hfstrEq hmaxFBnd hnfLt hdstBnd fun hcBnd _ _ _ _ _ => ?_
  let cSl := (fsJ.drop cOff).take ss
  have hcSlWf : sbnSlotWf cSl 0 maxLimbs := sbnSlotWf_slice_of fsJ cOff maxLimbs ss hssEq
    hcBnd (by simpa [Nat.one_mul] using hJNewWf 1 (Nat.add_comm nVars 2 ▸ Nat.lt_add_right _
      (by decide)))
  have hcSlDec : decodeSbnAt cSl 0 = decodeSbnAt fsJ cOff := decodeSbnAt_slice fsJ cOff
    maxLimbs ss hssEq hcBnd (by simpa [Nat.one_mul] using (hJNewWf 1
      (Nat.add_comm nVars 2 ▸ Nat.lt_add_right _ (by decide))).2.2.1)
  have hmb4Sl : (array64 cSlotPtr cSl ⋆ array64 tmp1Ptr t1 ⋆ (array64 oneSlotPtr t2 ⋆
      array64 tmp0Ptr t0 ⋆ array64 bstack bs4 ⋆ sliceRest facts fsJ cOff ss ⋆ R)) mb4 :=
    s6_hn (sep_slice_out_at (m := mb4) (sl := cSl) hcBnd hcSlotEq (s6_21 hmb4))
  clear hmb4 hmb3 hmb2 hmb1 hmB hmJ
  have hss2 : maxLimbs + 2 ≤ tstr := hssEq ▸ htstrLo
  fsteps_straight
  refine sbn_neg_copy_group_wp hCopy hcSlWf (ht1Len.symm ▸ Nat.add_comm maxLimbs 2 ▸ hss2) hmb4Sl ?_
  intro t1New m7 ht1NewLen hm7 ht1NewWf ht1NewDec
  have hm7Re := sep_slice_back_at (m := m7) (sl := cSl) hcBnd hcSlotEq (s6_hb hm7)
  clear hm7
  have ht2Ge3 : 3 ≤ t2.length := ht2Len.symm ▸ Nat.le_trans (Nat.add_le_add_right hml1 2) hss2
  refine lia_bn_store3_one (p := oneSlotPtr) (xs := t2)
    (R := array64 tmp1Ptr t1New ⋆ array64 tmp0Ptr t0 ⋆ array64 bstack bs4 ⋆ array64 facts fsJ ⋆ R)
    ht2Ge3 (s6_ho hm7Re) fun o3 mo3 ho3Eq ho3 hm_o3 => by
      clear hm7Re
      rcases sbnSlotWf_u64_pos t2 1#64 maxLimbs hml1 (ht2Len.symm ▸ hss2) (d_true rfl) with
        ⟨ho3Wf, ho3Dec⟩
      let rcOff := sp * (fstr + 1) + 2 + ss
      have hrcBnd : rcOff + ss ≤ bs4.length := hbs4Len.symm ▸ hrcBnd0
      let rcPtr := bstack + (spBv * (fstrBv + (1 : BitVec 64))) * (8 : BitVec 64) +
        (2 : BitVec 64) * (8 : BitVec 64) + ssBv * (8 : BitVec 64)
      have hrcAddr : rcPtr = bstack + BitVec.ofNat 64 (8 * rcOff) := ptr_off_add3 bstack
        (spBv * (fstrBv + (1 : BitVec 64))) (2 : BitVec 64) ssBv (sp * (fstr + 1)) 2 ss
        hbbaseEq rfl hssBv hrc8Lt
      let rcSl := (bs4.drop rcOff).take ss; have hrcSlLen : rcSl.length = ss := take_drop_len hrcBnd
      have hmo3Sl : (array64 tmp1Ptr t1New ⋆ array64 oneSlotPtr o3 ⋆ array64 rcPtr rcSl ⋆
          array64 tmp0Ptr t0 ⋆ (sliceRest bstack bs4 rcOff ss ⋆ array64 facts fsJ ⋆ R)) mo3 :=
        s6_ha (sep_slice_out_at (m := mo3) (sl := rcSl) hrcBnd hrcAddr (s6_hm hm_o3))
      clear hm_o3; fsteps_straight; apply wp_call_of_spec; apply hAddS
      dsimp only [sbnAddSignedSpec, vals, Tup.map]; simp only [arg_val_var]
      have htstrLt : tstr < 2 ^ 58 := Nat.lt_of_le_of_lt htstrHi (by decide)
      have hssLt : ss < 2 ^ 58 := Nat.lt_of_le_of_lt hssHi (by decide)
      refine ⟨t1New, o3, rcSl, t0, sliceRest bstack bs4 rcOff ss ⋆ array64 facts fsJ ⋆ R,
        hmlBv.symm ▸ hml1, hmlBv.symm ▸ hml64, hmlBv.symm ▸ ht1NewWf,
          hmlBv.symm ▸ ho3Eq.symm ▸ ho3Wf,
        hmlBv.symm ▸ hrcSlLen.symm ▸ hssEq.symm ▸ Nat.le_refl _,
        hmlBv.symm ▸ ht0Len.symm ▸ Nat.le_trans (Nat.le_succ _) hss2,
          (ht1NewLen.trans ht1Len).symm ▸ htstrLt,
        (ho3.trans ht2Len).symm ▸ htstrLt, hrcSlLen.symm ▸ hssLt, ht0Len.symm ▸ htstrLt, hmo3Sl, ?_⟩
      intro rAdd rc' t0' m8 hrAdd hrc'Len ht0'Len hm8 hokAdd
      have hrc'Ss : rc'.length = ss := hrc'Len.trans hrcSlLen
      let bs5 := bs4.take rcOff ++ rc' ++ bs4.drop (rcOff + ss)
      have hbs5Len : bs5.length = bs.length :=
        (list_splice_length bs4 rc' rcOff ss hrcBnd hrc'Ss).trans hbs4Len
      have hm8Re : (array64 facts fsJ ⋆ array64 bstack bs5 ⋆ array64 tmp0Ptr t0' ⋆
          array64 tmp1Ptr t1New ⋆ array64 oneSlotPtr o3 ⋆ R) m8 :=
        s6_f2 (sep_slice_in_at (m := m8) (ys := rc') hrcBnd hrc'Ss hrcAddr (s6_hr hm8))
      clear hm8
      fguard_ok (hFail bs5 t0' t1New o3 m8 hbs5Len (ht0'Len.trans ht0Len) (ht1NewLen.trans ht1Len)
        (ho3.trans ht2Len) hm8Re) => hrAddNe
      rcases hokAdd (hrAdd.resolve_left hrAddNe) with ⟨hrc'Wf, hrc'Dec⟩; rw [hmlBv] at hrc'Wf
      have hKeep := bnFrame_splice_keep bs bs4 rc' nVars maxLimbs ss fstr sp rcOff ss
        hssEq hfstrEq hrcBnd hrc'Ss (Nat.le_of_lt hspLtRc) (fun j hj => (hbs4Pre j hj).1)
        (fun j hj => (hbs4Pre j hj).2)
      refine hExit (spBv * (fstrBv + (1 : BitVec 64))) bs5 t0' t1New o3 m8 hbbaseEq hbs5Len
        (ht0'Len.trans ht0Len) (ht1NewLen.trans ht1Len) (ho3.trans ht2Len) hm8Re hKeep.1 hKeep.2
        (by rw [list_splice_getD_lt bs4 rc' rcOff ss (sp * (fstr + 1)) hrcBnd hspLtRc]; exact hbs4N)
        (by
          rw [list_splice_getD_lt bs4 rc' rcOff ss (sp * (fstr + 1) + 1) hrcBnd hsp1LtRc]
          exact hbs4K)
        (sbnSlotWf_splice_disjoint bs4 rc' rcOff ss (sp * (fstr + 1) + 2) maxLimbs hrcBnd hrc'Ss
          (Or.inl hdivLeRc) hbs4DivWf)
        (sbnSlotWf_splice_self bs4 rc' rcOff maxLimbs ss hssEq hrcBnd hrc'Ss hrc'Wf)
        (by rw [decodeSbnAt_splice_self bs4 rc' rcOff maxLimbs ss hssEq hrcBnd hrc'Ss hrc'Wf,
          hrc'Dec, ht1NewDec, hcSlDec, ho3Eq, ho3Dec]; rfl)
private theorem lia_branch_bn_neg_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {facts bstack : BitVec 64}
    {fsJ bs0 bs5 : List (BitVec 64)} {R : Mem 64 → Prop} {m5 : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr : Nat}
    {nVarsBv nfBv dstBv ssBv bbaseBv : BitVec 64} {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096) (_hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096)
    (hspLt : sp < maxDepth) (hmdLe : maxDepth ≤ 256) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hbbaseEq : bbaseBv.toNat = sp * (fstr + 1)) (hfsLen : fsJ.length = maxFacts * fstr)
    (hbs0Len : bs0.length = maxDepth * (fstr + 1)) (hbs5Len : bs5.length = bs0.length)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hbs5PreWf : ∀ j, j < sp → bnFrameSlotsWf bs5 nVars maxLimbs ss fstr j) (hbs5PreDec : ∀ j,
      j < sp → decodeBnFrame bs5 nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j)
    (hbs5N : bs5.getD (sp * (fstr + 1)) 0#64 = nfBv)
    (hbs5K : bs5.getD (sp * (fstr + 1) + 1) 0#64 = 0#64)
    (hbs5DivWf : sbnSlotWf bs5 (sp * (fstr + 1) + 2) maxLimbs)
    (hbs5ConstWf : sbnSlotWf bs5 (sp * (fstr + 1) + 2 + ss) maxLimbs)
    (hbs5ConstDec : decodeSbnAt bs5 (sp * (fstr + 1) + 2 + ss) =
      -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1)
    (hm5 : (array64 facts fsJ ⋆ array64 bstack bs5 ⋆ R) m5)
    (hExit : ∀ bsF mF, bsF.length = bs0.length → (array64 facts fsJ ⋆ array64 bstack bsF ⋆ R) mF →
      (∀ j, j < sp → bnFrameSlotsWf bsF nVars maxLimbs ss fstr j) → (∀ j, j < sp →
        decodeBnFrame bsF nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) → bsF.getD (sp *
        (fstr + 1)) 0#64 = nfBv → bsF.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 → bnFrameSlotsWf bsF
        nVars maxLimbs ss fstr sp → decodeSbnAt bsF (sp * (fstr + 1) + 2 + ss) = -decodeSbnAt fsJ
        (nFacts * fstr + 1 + ss) + 1 → (∀ u, u < nVars → decodeSbnAt bsF (sp * (fstr + 1) + 2 +
        (2 + u) * ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)) → wp Γ Q X exitExpr
        mF) :
    wp Γ Q X (brNegLoopSlice facts bstack nVarsBv ssBv dstBv bbaseBv exitExpr) m5 := by
  unfold brNegLoopSlice
  refine bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq
    hfstrEq fun hssHi _ hmaxFBnd hmaxBBnd _ => ?_
  have hdstBnd : nFacts * fstr + fstr ≤ fsJ.length := by
    rw [hfsLen]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  have hbbBnd : sp * (fstr + 1) + (fstr + 1) ≤ bs0.length := by
    rw [hbs0Len]; exact idx_mul_add_le sp maxDepth (fstr + 1) hspLt
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun p m2 =>
    ∃ bs2 : List (BitVec 64), (array64 facts fsJ ⋆ array64 bstack bs2 ⋆ R) m2 ∧
      NegPureInv fsJ bs0 bs2 nVars nFacts sp maxLimbs ss fstr p.1.toNat nfBv
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2 (fun J2 hJ2 => hJ2 (0#64, ())
    m5 ⟨bs5, hm5, hbs5Len, Nat.zero_le _, hbs5PreWf, hbs5PreDec, hbs5N, hbs5K, hbs5DivWf,
      hbs5ConstWf, hbs5ConstDec, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨bs2, hm2, hP⟩ h2Rec
  have hbs2Len := hP.1; have hv2Le := hP.2.1; have hBPreWf := hP.2.2.1; have hBPreDec := hP.2.2.2.1
  have hP2 := and_drop4 hP; have hBN := hP2.1; have hBK := hP2.2.1
  have hBDiv := hP2.2.2.1; have hBCWf := hP2.2.2.2.1
  have hP3 := and_drop4 hP2; have hBCDec := hP3.1; have hBCoeffs := hP3.2; clear hP hP2 hP3
  dsimp only [Blocks.get, id_eq]; fguard => hv2Lt0 hv2Ge0
  · have hv2Lt : v2.toNat < nVars := hnvEq ▸ hv2Lt0
    let lOff := nFacts * fstr + 1 + (2 + v2.toNat) * ss
    let rOff := sp * (fstr + 1) + 2 + (2 + v2.toNat) * ss
    refine bn_slot_arith hssEq hfstrEq hmaxFBnd hnfLt hdstBnd hv2Lt fun hlBnd _ hl8Lt _ _ _ => ?_
    refine bn_frame_arith hssEq hfstrEq hmaxBBnd hspLt (hbs2Len.symm ▸ hbbBnd) hv2Lt
      fun hrBnd _ hr8Lt hspLtR hsp1LtR hdivLeR hcLeR => ?_
    have h2vSs := mul_2add_ss_toNat v2 ssBv ss (Nat.le_trans hv2Le hnvLe) hssHi hssBv
    let lvPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + v2) * ssBv * (8 : BitVec 64)
    let rvPtr := bstack + bbaseBv * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + v2) * ssBv * (8 : BitVec 64)
    have hlvAddr : lvPtr = facts + BitVec.ofNat 64 (8 * lOff) := ptr_off_add3 facts dstBv
      (1 : BitVec 64) (((2 : BitVec 64) + v2) * ssBv) (nFacts * fstr) 1 ((2 + v2.toNat) * ss)
      hdstEq rfl h2vSs hl8Lt
    have hrvAddr : rvPtr = bstack + BitVec.ofNat 64 (8 * rOff) := ptr_off_add3 bstack bbaseBv
      (2 : BitVec 64) (((2 : BitVec 64) + v2) * ssBv) (sp * (fstr + 1)) 2 ((2 + v2.toNat) * ss)
      hbbaseEq rfl h2vSs hr8Lt
    let lvSl := (fsJ.drop lOff).take ss; let rvSl := (bs2.drop rOff).take ss
    have hrvLen : rvSl.length = ss := take_drop_len hrBnd
    have h2vLt : 2 + v2.toNat < nVars + 2 := Nat.add_comm 2 v2.toNat ▸ Nat.add_lt_add_right hv2Lt 2
    have hlvWf : sbnSlotWf lvSl 0 maxLimbs :=
      sbnSlotWf_slice_of fsJ lOff maxLimbs ss hssEq hlBnd (hJNewWf (2 + v2.toNat) h2vLt)
    have hlvDec : decodeSbnAt lvSl 0 = decodeSbnAt fsJ lOff :=
      decodeSbnAt_slice fsJ lOff maxLimbs ss hssEq hlBnd (hJNewWf (2 + v2.toNat) h2vLt).2.2.1
    have hm2Sl : (array64 lvPtr lvSl ⋆ array64 rvPtr rvSl ⋆
        (sliceRest facts fsJ lOff ss ⋆ sliceRest bstack bs2 rOff ss ⋆ R)) m2 :=
      s_no2 (sep_slice_out_at (m := m2) (sl := rvSl) hrBnd hrvAddr
        (s_no1 (sep_slice_out_at (m := m2) (sl := lvSl) hlBnd hlvAddr (s3_a hm2))))
    clear hm2; fsteps_straight
    refine sbn_neg_copy_group_wp hCopy hlvWf
      (hrvLen.symm ▸ hssEq ▸ Nat.add_comm maxLimbs 2 ▸ Nat.le_refl _) hm2Sl ?_
    intro rvNew m6 hrvNewLen hm6 hrvNewWf hrvNewDec
    have hrvNewSs : rvNew.length = ss := hrvNewLen.trans hrvLen
    let bs' := bs2.take rOff ++ rvNew ++ bs2.drop (rOff + ss)
    have hm6Re : (array64 facts fsJ ⋆ array64 bstack bs' ⋆ R) m6 :=
      s_ndn (sep_slice_in_at (m := m6) (ys := rvNew) hrBnd hrvNewSs hrvAddr
        (s_ni2 (sep_slice_back_at (m := m6) (sl := lvSl) hlBnd hlvAddr (s_ni1 hm6))))
    clear hm6
    have hv21 : (v2 + 1#64).toNat = v2.toNat + 1 :=
      bv64_add1_toNat v2 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hv2Lt) hnvLe)
        (by decide))
    fsteps_straight
    have hbs'Len : bs'.length = bs0.length :=
      (list_splice_length bs2 rvNew rOff ss hrBnd hrvNewSs).trans hbs2Len
    have hKeep := bnFrame_splice_keep bs0 bs2 rvNew nVars maxLimbs ss fstr sp rOff ss
      hssEq hfstrEq hrBnd hrvNewSs (Nat.le_of_lt hspLtR) hBPreWf hBPreDec
    refine h2Rec (v2 + 1#64, ()) m6 (Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _))
      ⟨bs', hm6Re, hbs'Len, hv21 ▸ hv2Lt, hKeep.1, hKeep.2,
      by rw [list_splice_getD_lt bs2 rvNew rOff ss (sp * (fstr + 1)) hrBnd hspLtR]; exact hBN,
      by rw [list_splice_getD_lt bs2 rvNew rOff ss (sp * (fstr + 1) + 1) hrBnd hsp1LtR]; exact hBK,
      sbnSlotWf_splice_disjoint bs2 rvNew rOff ss (sp * (fstr + 1) + 2) maxLimbs hrBnd hrvNewSs
        (Or.inl hdivLeR) hBDiv,
      sbnSlotWf_splice_disjoint bs2 rvNew rOff ss (sp *
        (fstr + 1) + 2 + ss) maxLimbs hrBnd hrvNewSs (Or.inl hcLeR) hBCWf,
      by rw [decodeSbnAt_splice_disjoint bs2 rvNew rOff ss (sp * (fstr + 1) + 2 + ss)
        maxLimbs hrBnd hrvNewSs (Or.inl hcLeR) hBCWf]; exact hBCDec,
      fun u hu => ?_⟩
    have hu' : u < v2.toNat + 1 := hv21 ▸ hu
    by_cases heq : u = v2.toNat
    · subst heq;
      exact ⟨sbnSlotWf_splice_self bs2 rvNew rOff maxLimbs ss hssEq hrBnd hrvNewSs hrvNewWf,
        by rw [decodeSbnAt_splice_self bs2 rvNew rOff maxLimbs ss hssEq hrBnd hrvNewSs hrvNewWf,
          hrvNewDec, hlvDec]⟩
    · have hp := hBCoeffs u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
      have hd := slot_disj (sp * (fstr + 1) + 2) (2 + u) (2 + v2.toNat) maxLimbs ss hssEq
        (fun h => heq (Nat.add_left_cancel h))
      exact ⟨sbnSlotWf_splice_disjoint bs2 rvNew rOff ss _ maxLimbs hrBnd hrvNewSs hd hp.1, by
        rw [decodeSbnAt_splice_disjoint bs2 rvNew rOff ss _ maxLimbs hrBnd hrvNewSs hd hp.1]
        exact hp.2⟩
  · have hv2Eq : v2.toNat = nVars := Nat.le_antisymm hv2Le (hnvEq ▸ hv2Ge0)
    refine hExit bs2 m2 hbs2Len hm2 hBPreWf hBPreDec hBN hBK (fun k hk => ?_) hBCDec
      (fun u hu => (hBCoeffs u (hv2Eq.symm ▸ hu)).2)
    match k with
    | 0 => simpa using hBDiv
    | 1 => simpa [Nat.one_mul] using hBCWf
    | u + 2 =>
      rw [Nat.add_comm u 2]
      exact (hBCoeffs u (hv2Eq.symm ▸ Nat.lt_of_add_lt_add_right hk)).1
private theorem lia_branch_bn_push_and_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {cert mPtr facts bstack tmp0Ptr tmp1Ptr oneSlotPtr tmp3Ptr cSlotPtr : BitVec 64}
    {cs msJ fs fsJ bs t0J t1J t2 t3J : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr tstr : Nat}
    {nVarsBv nfBv spBv maxLimbsBv ssBv fstrBv dstBv : BitVec 64}
    (hmsJLen : msJ.length = 16) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hmlBv : maxLimbsBv.toNat = maxLimbs)
    (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hfstrBv : fstrBv.toNat = fstr)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096) (hspLt : sp < maxDepth)
    (hmdLe : maxDepth ≤ 256) (hnfBv : nfBv.toNat = nFacts) (hspBv : spBv.toNat = sp)
    (hdstEq : dstBv.toNat = nFacts * fstr)
    (hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * (nFacts * fstr + 1 + ss)))
    (hfsLen : fs.length = maxFacts * fstr) (hfsJLen : fsJ.length = fs.length)
    (hbsLen : bs.length = maxDepth * (fstr + 1)) (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132)
    (ht0JL : t0J.length = tstr) (ht1JL : t1J.length = tstr) (ht2L : t2.length = tstr)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hBsWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hmJ : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 bstack bs ⋆
      array64 tmp0Ptr t0J ⋆ array64 tmp1Ptr t1J ⋆ array64 oneSlotPtr t2 ⋆ array64 tmp3Ptr t3J ⋆
      R) mJ)
    (hFail : ∀ bs' t0' t1' t2' m', bs'.length = bs.length → t0'.length = tstr → t1'.length = tstr →
      t2'.length = tstr → (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 bstack
      bs' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr
      t3J ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ mp2 bsF t0' t1' t2' mm2, mp2.length = 16 → bsF.length = bs.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → (array64 cert cs ⋆ array64 mPtr
      mp2 ⋆ array64 facts fsJ ⋆ array64 bstack bsF ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆
      array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3J ⋆ R) mm2 → mp2 = (msJ.set 1 (nfBv + 1#64)).set
      3 (spBv + 1#64) → (∀ j, j < sp → bnFrameSlotsWf bsF nVars maxLimbs ss fstr j) → (∀ j, j < sp →
      decodeBnFrame bsF nVars ss fstr j = decodeBnFrame bs nVars ss fstr j) →
      (bsF.getD (sp * (fstr + 1)) 0#64).toNat = nFacts → bsF.getD (sp * (fstr + 1) + 1) 0#64 =
      0#64 → bnFrameSlotsWf bsF nVars maxLimbs ss fstr sp → decodeSbnAt bsF (sp * (fstr + 1) + 2 +
      ss) = 1 - decodeSbnAt fsJ (nFacts * fstr + 1 + ss) → (∀ u, u < nVars → decodeSbnAt bsF
      (sp * (fstr + 1) + 2 + (2 + u) * ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)) →
      Q (1#64, ()) mm2) :
    wp Γ Q X (brPushAndFinishSub mPtr facts bstack tmp0Ptr nVarsBv nfBv spBv
      maxLimbsBv ssBv fstrBv tmp1Ptr oneSlotPtr dstBv cSlotPtr) mJ := by
  fsplit_wp brPushHdrSlice_eq
  refine lia_branch_bn_push_hdr hCopy hAddS (tmp0Ptr := tmp0Ptr) (tmp1Ptr := tmp1Ptr)
    (oneSlotPtr := oneSlotPtr) (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 tmp3Ptr t3J ⋆ R)
    (fsJ := fsJ) (bs := bs) (t0 := t0J) (t1 := t1J) (t2 := t2) (mJ := mJ) (nfBv := nfBv)
    (spBv := spBv) (maxLimbsBv := maxLimbsBv) (ssBv := ssBv) (fstrBv := fstrBv)
    (cSlotPtr := cSlotPtr) hnvLe hml1 hml64 hmlBv hssEq hssBv hfstrEq hfstrBv hnfLt hmfLe hspLt
    hmdLe hspBv hcSlotEq (by rw [hfsJLen, hfsLen]) hbsLen htstrLo htstrHi ht0JL ht1JL ht2L hJNewWf
    hBsWf (s9_h hmJ) (fun bs' t0' t1' t2' m' hbl h0 h1 h2 hm' =>
      hFail bs' t0' t1' t2' m' hbl h0 h1 h2 (s9_fh hm')) ?_
  intro bbaseBv bs5 t0' t1' t2' m8 hbbaseEq hbs5Len ht0'L ht1'L ht2'L hm8
    hbs5PreWf hbs5PreDec hbs5N hbs5K hbs5DivWf hbs5CWf hbs5CDec
  refine lia_branch_bn_neg_loop hCopy (R := array64 cert cs ⋆ array64 mPtr msJ ⋆
      array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3J ⋆ R)
    (bs0 := bs) (bs5 := bs5) (nVarsBv := nVarsBv) (nfBv := nfBv) (dstBv := dstBv) (ssBv := ssBv)
    (bbaseBv := bbaseBv) hnvEq hnvLe hml1 hml64 hssEq hssBv hfstrEq hnfLt hmfLe hspLt hmdLe hdstEq
    hbbaseEq (by rw [hfsJLen, hfsLen]) hbsLen hbs5Len hJNewWf hbs5PreWf hbs5PreDec hbs5N hbs5K
    hbs5DivWf hbs5CWf hbs5CDec (s9_n hm8) ?_
  intro bsF mF hbsFLen hmF hBFPreWf hBFPreDec hBFN hBFK hBFSpWf hBFCDec hBFNeg
  fsteps_straight
  have hmFM := s9_m hmF
  refine wp_store_u64_imm 1 hmFM (hmsJLen ▸ d_true rfl) fun mm1 hmm1 => ?_
  fsteps_straight
  refine wp_store_u64_imm 3 hmm1
    (by rw [List.length_set, hmsJLen]; exact d_true rfl) fun mm2 hmm2 => ?_
  fsteps_straight
  exact hDone _ bsF t0' t1' t2' mm2
    ((List.length_set ..).trans ((List.length_set ..).trans hmsJLen)) hbsFLen ht0'L ht1'L ht2'L
    (s9_fm hmm2) rfl hBFPreWf hBFPreDec (hBFN ▸ hnfBv) hBFK hBFSpWf
    (by rw [hBFCDec, Int.add_comm]; rfl) hBFNeg

/-- WP soundness of `lia_branch_bn`. -/
public theorem lia_branch_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec) :
    ∀ xs m Q X, liaBranchBnSpec xs m Q X → Func.wp Γ lia_branch_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, tmp, ⟨⟩⟩ m Q X hSpec
  fsplit_wp brPrologueSlice_eq
  refine wp_let_tail fun kZero hkZero => ?_
  unfold brPrologueSlice
  rcases hSpec with ⟨cs, ms, fs, bs, ts, R, hS1⟩
  have hcwords := hS1.1; have hcsLt := hS1.2.1; have hcfg := hS1.2.2.1; have hnfLe := hS1.2.2.2.1
  have hS2 := and_drop4 hS1; have hspLe := hS2.1; have hoffLe := hS2.2.1
  have hfsLen := hS2.2.2.1; have hbsLen := hS2.2.2.2.1
  have hS3 := and_drop4 hS2; have htsLen := hS3.1; have hFsWf := hS3.2.1
  have hBsWf := hS3.2.2.1; have hm := hS3.2.2.2.1; have hQ := hS3.2.2.2.2
  have hmsLen := hcfg.1; have hml1 := hcfg.2.1; have hml64 := hcfg.2.2.1; have hnvLe := hcfg.2.2.2.1
  have hC2 := and_drop4 hcfg; have hmfLe := hC2.1; have hmdLe := hC2.2.1
  have hC3 := and_drop4 hC2; have hssEq := hC3.1; have hfstrEq := hC3.2.1; have hcapEq := hC3.2.2.1
  clear hS1 hS2 hS3 hcfg hC2 hC3
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat; let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat; let tstr := cap + 2
  refine bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq
    hfstrEq fun hssHi _ hmaxFBnd hmaxBBnd _ => ?_
  have hFail0 : ∀ (ms' fs' bs' ts' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      fs'.length = fs.length → bs'.length = bs.length → ts'.length = ts.length → (array64 cert cs ⋆
        array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m' := fun ms' fs' bs' ts' m' hml hfl hbl htl hm' =>
    hQ 0#64 ms' fs' bs' ts' m' (Or.inl rfl) hml hfl hbl htl hm' (fun h => absurd h (d_true rfl))
  have hmM := s6_2 hm
  refine wp_ld_meta9 hmM hmsLen ?_
  fguard_ok (hFail0 ms fs bs ts m hmsLen rfl rfl rfl hm) => hnfLt
  fguard_ok (hFail0 ms fs bs ts m hmsLen rfl rfl rfl hm) => hspLt; clear hmM
  have hdstLt32 : nFacts * fstr < 2 ^ 32 := nat_le_of_mul_lt hnfLt hmaxFBnd
  have hdstEq : (ms.getD 1 0#64 * ms.getD 7 0#64).toNat = nFacts * fstr := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_trans hdstLt32 (d_true rfl))]
  have hdstBnd : nFacts * fstr + fstr ≤ fs.length :=
    hfsLen.symm ▸ idx_mul_add_le nFacts maxFacts fstr hnfLt
  refine bn_c_slot_arith hssEq hfstrEq hmaxFBnd hnfLt hdstBnd
    fun hcBnd0 hc8Lt hnfLtC hdivLeC hdstLt2 hdivBndC => ?_
  have hdstLt64 : nFacts * fstr + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hdstLt32) 2) (by decide)
  have hmF := s6_3 hm
  fsteps_straight
  generalize hdstV : ms.getD 1 0#64 * ms.getD 7 0#64 = dstBv at hdstEq ⊢
  refine wp_store_u64_addr hmF (by dsimp only; rw [bv64_mul8_eq, hdstEq])
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hdstLt2) fun m1 hm1 => ?_
  fsteps_straight; refine wp_store_u64_k hm1 1 hdstEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hdstLt64)
    (by
      rw [List.length_set]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hdstLt2) fun m2 hm2 => ?_
  fsteps_straight; refine wp_store_u64_k hm2 2 hdstEq hdstLt64
    (by rw [List.length_set, List.length_set]; exact hdstLt2) fun m3 hm3 => ?_
  let fs3 :=
    ((fs.set (nFacts * fstr) 0#64).set (nFacts * fstr + 1) 0#64).set (nFacts * fstr + 2) 0#64
  refine getD0_set3_all fs (nFacts * fstr) 0#64 0#64 0#64 hdstLt2
    fun hfs3Len hfs3Lt hfs3K hfs3D0 hfs3D1 => ?_
  have hfs3Pre : ∀ i, i < nFacts → bnFactSlotsWf fs3 nVars maxLimbs ss fstr i ∧
      decodeBnFact fs3 nVars ss fstr i = decodeBnFact fs nVars ss fstr i := fun i hi =>
    let hb := hfs3Len.symm ▸ hfsLen.symm ▸ Nat.mul_le_mul_right fstr (Nat.lt_trans hi hnfLt)
    let heq : ∀ k, k < fstr → fs3.getD (i * fstr + k) 0#64 = fs.getD (i * fstr + k) 0#64 :=
      fun k hk => hfs3Lt _ (nat_mul_add_lt hi hk)
    ⟨bnFactSlotsWf_of_eq_region fs fs3 nVars maxLimbs ss fstr i hssEq hfstrEq hb heq (hFsWf i hi),
     decodeBnFact_of_eq_region fs fs3 nVars maxLimbs ss fstr i hssEq hfstrEq hb heq (hFsWf i hi)⟩
  have hfs3DivWf : sbnSlotWf fs3 (nFacts * fstr + 1) maxLimbs :=
    sbnSlotWf_of_zero_hdr fs3 (nFacts * fstr + 1) maxLimbs (hfs3Len.symm ▸ hdivBndC) hfs3D0 hfs3D1
  let cOff := nFacts * fstr + 1 + ss; have hcBnd : cOff + ss ≤ fs3.length := hfs3Len.symm ▸ hcBnd0
  let cSlotPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
    ms.getD 6 0#64 * (8 : BitVec 64)
  have hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * cOff) :=
    ptr_off_add3 facts dstBv (1 : BitVec 64) (ms.getD 6 0#64)
      (nFacts * fstr) 1 ss hdstEq rfl rfl hc8Lt
  let cSl := (fs3.drop cOff).take ss; have hcSlLen : cSl.length = ss := take_drop_len hcBnd
  have hm3Sl : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 cSlotPtr cSl ⋆
      (sliceRest facts fs3 cOff ss ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆ R)) m3 :=
    s6_bo (sep_slice_out_at (m := m3) (sl := cSl) hcBnd hcSlotEq hm3)
  clear hm3 hm2 hm1 hmF hm; fsteps_straight; apply wp_call_of_spec; apply hRead
  dsimp only [vals, Tup.map]
  rw [arg_val_var, arg_val_var, arg_val_var, arg_val_var, arg_val_var]
  dsimp only [sbnReadSpec]
  refine ⟨cs, ms, cSl, sliceRest facts fs3 cOff ss ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆ R,
    hcwords, hcsLt, hmsLen, hoffLe, hml1, hml64,
    hcSlLen.symm ▸ hssEq.symm ▸ Nat.le_refl _,
    hcSlLen.symm ▸ Nat.lt_of_le_of_lt hssHi (by decide), hm3Sl, ?_⟩
  intro r1 ms1 cSl' m4 hr1 hms1Len hcSl'Len hm4 hok1
  have hcSl'Ss : cSl'.length = ss := hcSl'Len.trans hcSlLen
  let fs4 := fs3.take cOff ++ cSl' ++ fs3.drop (cOff + ss)
  have hfs4Len : fs4.length = fs.length :=
    (list_splice_length fs3 cSl' cOff ss hcBnd hcSl'Ss).trans hfs3Len
  have hm4Re : (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs4 ⋆
      array64 bstack bs ⋆ array64 tmp ts ⋆ R) m4 :=
    s6_f3 (sep_slice_in_at (m := m4) (ys := cSl') hcBnd hcSl'Ss hcSlotEq (s6_bi hm4))
  clear hm4
  fguard_split _, hr1Ne => exact hFail0 ms1 fs4 bs ts m4 hms1Len hfs4Len rfl rfl hm4Re
  rcases hok1 (hr1.resolve_left hr1Ne) with ⟨hms1Same, hms1OffGt, hms1OffLe, hcSl'Wf⟩
  refine lia_bn_pop_cert_word (cert := cert) (cwords := cwords) (mPtr := mPtr) (ms0 := ms)
    (R := array64 facts fs4 ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆ R) hcwords hcsLt hms1Len hms1Same
    (s6_12 hm4Re) (hFail0 ms1 fs4 bs ts m4 hms1Len hfs4Len rfl rfl hm4Re) ?_
  intro hoff1Lt ms2 m5 hms2Eq hms2Len hms2Same hms2Off hm5
  fguard_split _ => exact hFail0 ms2 fs4 bs ts m5 hms2Len hfs4Len rfl rfl (s6_f12 hm5)
  fsteps_straight
  have hKeep := bnFact_splice_keep fs fs3 cSl' nVars maxLimbs ss fstr nFacts cOff ss hssEq hfstrEq
    hcBnd hcSl'Ss (Nat.le_of_lt hnfLtC) (fun i hi => (hfs3Pre i hi).1) (fun i hi =>
      (hfs3Pre i hi).2)
  rw [← hkZero]; clear hkZero
  change wp Γ Q X (brZeroLoopSlice _ _ _ _ (brTermLoopSlice _ _ _ _ _ _ _ _ _ _ _ _
    (brPushAndFinishSub _ _ _ _ _ _ _ _ _ _ _ _ _ _))) m5
  refine lia_branch_bn_zero_loop (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 bstack bs ⋆
      array64 tmp ts ⋆ R) (fs0 := fs) (fs4 := fs4) (nVarsBv := ms.getD 0 0#64) (dstBv := dstBv)
    (ssBv := ms.getD 6 0#64) rfl hnvLe hml1 hml64 hssEq rfl hfstrEq hnfLt hmfLe hdstEq hfsLen
    hfs4Len hKeep.1 hKeep.2
    (by rw [list_splice_getD_lt fs3 cSl' cOff ss (nFacts * fstr) hcBnd hnfLtC]; exact hfs3K)
    (sbnSlotWf_splice_disjoint fs3 cSl' cOff ss (nFacts * fstr + 1) maxLimbs hcBnd hcSl'Ss
      (Or.inl hdivLeC) hfs3DivWf)
    (sbnSlotWf_splice_self fs3 cSl' cOff maxLimbs ss hssEq hcBnd hcSl'Ss hcSl'Wf) (s6_123 hm5) ?_
  intro fsV mV hfsVLen hmV hVPreWf hVPreDec hVk hVNewWf
  have htstrLe : tstr ≤ 132 := by
    dsimp only [tstr, cap]; rw [hcapEq]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml64) 2) 2
  have hssLeTstr : ss ≤ tstr := by
    dsimp only [tstr, cap, ss]; rw [hssEq, hcapEq]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_mul_of_pos_left maxLimbs (d_true rfl : 0 < 2))
      (Nat.le_add_right _ 2)) 2
  let tsBv := ms.getD 8 0#64 + (2 : BitVec 64)
  have htsBv : tsBv.toNat = tstr := bv64_add_k_toNat _ 2 (Nat.lt_of_le_of_lt htstrLe (by decide))
  have hkts : ∀ k ≤ 3, (BitVec.ofNat 64 k * tsBv).toNat = k * tstr := fun k hk => by
    have hkm := Nat.mul_le_mul hk htstrLe
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, htsBv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkm (by decide))]
  let tmp1Ptr := tmp + tsBv * (8 : BitVec 64)
  let oneSlotPtr := tmp + (2 : BitVec 64) * tsBv * (8 : BitVec 64)
  let tmp3Ptr := tmp + (3 : BitVec 64) * tsBv * (8 : BitVec 64)
  have htmp1Eq :=
    ptr_off_add1 tmp tsBv tstr htsBv (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 htstrLe)
    (by decide))
  have honeEq := ptr_off_add1 tmp ((2 : BitVec 64) * tsBv) (2 * tstr) (hkts 2 (by decide))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 2 htstrLe)) (by decide))
  have htmp3Eq := ptr_off_add1 tmp ((3 : BitVec 64) * tsBv) (3 * tstr) (hkts 3 (by decide))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 3 htstrLe)) (by decide))
  refine with_tmp_split6 (tmp := tmp) (m := mV) htsLen (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆
      array64 facts fsV ⋆ array64 bstack bs ⋆ R) (s6_35 hmV)
    fun t0 t1 t2 t3 t4 t5 ht0L ht1L ht2L ht3L ht4L ht5L hmV6 => ?_
  clear hmV; let T45 := array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
    array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5
  have hmVSp : (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fsV ⋆ array64 tmp t0 ⋆
      array64 tmp1Ptr t1 ⋆ array64 tmp3Ptr t3 ⋆ (array64 oneSlotPtr t2 ⋆ T45 ⋆ array64 bstack bs ⋆
        R)) mV := by
    dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45]; rw [htmp1Eq, honeEq, htmp3Eq]; exact s_t6i hmV6
  clear hmV6; have hJoinFail : ∀ ms' fs' bs' t0' t1' t2' t3' m',
      ms'.length = 16 → fs'.length = fs.length → bs'.length = bs.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → t3'.length = tstr →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆
        array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3' ⋆
        T45 ⋆ R) m' → Q (0#64, ()) m' :=
          fun ms' fs' bs' t0' t1' t2' t3' m' hml hfl hbl h0 h1 h2 h3 hm' => by
    dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45] at hm'
    rw [htmp1Eq, honeEq, htmp3Eq] at hm'
    have hsub := bn_tmp_rejoin6_sep (tmp := tmp) (m := m') h0 h1 h2 h3 ht4L ht5L
      (R := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆
        R) (s_t6o hm')
    exact hFail0 ms' fs' bs' (t0' ++ t1' ++ t2' ++ t3' ++ t4 ++ t5) m' hml hfl hbl
      ((list_len6_eq h0 h1 h2 h3 ht4L ht5L).trans htsLen.symm) (s6_f5 hsub)
  refine lia_branch_bn_term_loop hCopy hRead hAddS (ms0 := ms) (ms2 := ms2) (fs0 := fs) (fsV := fsV)
    (t0 := t0) (t1 := t1) (t3 := t3) (mV := mV) (nVarsBv := ms.getD 0 0#64)
    (maxLimbsBv := ms.getD 5 0#64) (dstBv := dstBv) (ssBv := ms.getD 6 0#64) hcwords hcsLt hms2Len
    hms2Same (Nat.le_trans (Nat.le_of_lt hms1OffGt) (hms2Off.symm ▸ Nat.le_succ _))
      (hms2Off ▸ hoff1Lt)
    rfl hnvLe hml1 hml64 rfl hssEq rfl hfstrEq hnfLt hmfLe hdstEq hfsLen hfsVLen hssLeTstr htstrLe
    ht0L ht1L ht3L hVPreWf hVPreDec hVk hVNewWf hmVSp
    (fun ms' fs' t0' t1' t3' m' hml hfl h0 h1 h3 hm' =>
      hJoinFail ms' fs' bs t0' t1' t2 t3' m' hml hfl rfl h0 h1 ht2L h3 (s_t6jf hm')) ?_
  intro msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JL ht1JL ht3JL hmJ
    hmsJSame hoff0J hoffJLe hJPreWf hJPreDec hJk hJNewWf
  clear hmVSp hm4Re hm3Sl
  refine lia_branch_bn_push_and_finish hCopy hAddS (cert := cert) (cs := cs) (tmp0Ptr := tmp)
    (tmp1Ptr := tmp1Ptr) (oneSlotPtr := oneSlotPtr) (tmp3Ptr := tmp3Ptr) (cSlotPtr := cSlotPtr)
    (R := T45 ⋆ R) (msJ := msJ) (fs := fs) (fsJ := fsJ) (bs := bs) (t0J := t0J) (t1J := t1J)
    (t2 := t2) (t3J := t3J) (mJ := mJ) (nVarsBv := ms.getD 0 0#64) (nfBv := ms.getD 1 0#64)
    (spBv := ms.getD 3 0#64) (maxLimbsBv := ms.getD 5 0#64) (ssBv := ms.getD 6 0#64)
    (fstrBv := ms.getD 7 0#64) (dstBv := dstBv) hmsJLen rfl hnvLe hml1 hml64 rfl hssEq rfl hfstrEq
    rfl hnfLt hmfLe hspLt hmdLe rfl rfl hdstEq hcSlotEq hfsLen hfsJLen hbsLen hssLeTstr htstrLe
    ht0JL ht1JL ht2L hJNewWf hBsWf (s_t6pf hmJ)
    (fun bs' t0' t1' t2' m' hbl h0 h1 h2 hm' =>
      hJoinFail msJ fsJ bs' t0' t1' t2' t3J m' hmsJLen hfsJLen hbl h0 h1 h2 ht3JL (s_t6pf2 hm')) ?_
  intro mp2 bsF t0' t1' t2' mm2 hmp2Len hbsFLen ht0'L ht1'L ht2'L hmm2 hmp2Eq
    hBFPreWf hBFPreDec hBFN hBFK hBFSpWf hBFCDec hBFNeg
  dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45] at hmm2
  rw [htmp1Eq, honeEq, htmp3Eq] at hmm2
  have hmm2Re := bn_tmp_rejoin6_sep (tmp := tmp) (m := mm2) ht0'L ht1'L ht2'L ht3JL ht4L ht5L
    (R := array64 cert cs ⋆ array64 mPtr mp2 ⋆ array64 facts fsJ ⋆ array64 bstack bsF ⋆
      R) (s_t6re hmm2)
  refine hQ 1#64 mp2 fsJ bsF (t0' ++ t1' ++ t2' ++ t3J ++ t4 ++ t5) mm2 (Or.inr rfl) hmp2Len
    hfsJLen hbsFLen ((list_len6_eq ht0'L ht1'L ht2'L ht3JL ht4L ht5L).trans htsLen.symm)
      (s6_f5 hmm2Re) (fun _ => ?_)
  rcases bn_meta_branch_set13 ms msJ hmsLen hmsJLen
    (Nat.lt_of_lt_of_le hnfLt (Nat.le_trans hmfLe (d_true rfl)))
    (Nat.lt_of_lt_of_le hspLt (Nat.le_trans hmdLe (d_true rfl))) hmsJSame with
    ⟨_, hCfg, hmp1, hmp3, hmp10⟩
  rw [← hmp2Eq] at hCfg hmp1 hmp3 hmp10
  have hFsWf' : ∀ i < nFacts + 1, bnFactSlotsWf fsJ nVars maxLimbs ss fstr i := fun i hi =>
    if h : i < nFacts then hJPreWf i h else (Nat.le_antisymm (Nat.lt_succ_iff.mp hi)
      (Nat.le_of_not_lt h)) ▸ hJNewWf
  have hBsWf' : ∀ j < sp + 1, bnFrameSlotsWf bsF nVars maxLimbs ss fstr j := fun j hj =>
    if h : j < sp then hBFPreWf j h else (Nat.le_antisymm (Nat.lt_succ_iff.mp hj)
      (Nat.le_of_not_lt h)) ▸ hBFSpWf
  refine ⟨hCfg, hmp1, hnfLt, hmp3, hspLt, hmp10.symm ▸ hoff0J, hmp10.symm ▸ hoffJLe,
    hFsWf', hBsWf',
      fun hBsPre => GrindScalarCoeff.bnBStackBounds_push bs bsF nVars ss fstr nFacts sp
      hBFPreDec hBFN hBsPre, fun ctx hI => ?_⟩
  rw [GrindScalarCoeff.bnSemInv_eq] at hI ⊢
  rcases hCfg with ⟨_, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  rw [hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9, hmp1, hmp3]
  exact (GrindScalarCoeff.bigNum nVars maxFacts maxDepth maxLimbs ss fstr (ms.getD 8 0#64).toNat
    (ms.getD 9 0#64).toNat).branch_rule_sem ctx fs fsJ bs bsF nFacts sp hnfLt hspLt hJPreDec
    hBFPreDec hFsWf' hBsWf'
    (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hJk]; rfl)
    (by unfold GrindScalarCoeff.bigNum decodeBnFrame; dsimp only; exact hBFN)
    (by unfold GrindScalarCoeff.bigNum decodeBnFrame; dsimp only; rw [hBFK]; rfl)
    (by unfold GrindScalarCoeff.bigNum decodeBnFrame decodeBnFact; dsimp only
        rw [hBFCDec, Int.sub_eq_add_neg, Int.add_comm])
    (by
      unfold GrindScalarCoeff.bigNum decodeBnFrame
      simp only [List.length_map, List.length_range])
    (fun u hu => by
      have hu' : u < nVars := hu
      unfold GrindScalarCoeff.bigNum decodeBnFrame decodeBnFact; dsimp only
      fsimp [coeffRangeSimp, hu']; exact hBFNeg u hu')
    hI

/-! ## 3. `lia_unsat_bn` Loop, Contradiction & Pop Helpers + WP Proof -/

private theorem lia_unsat_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {nVars maxFacts maxLimbs ss fstr idN : Nat} {nVarsBv baseBv ssBv : BitVec 64}
    {exitExpr : Expr Val Cont [i64]} (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (_hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hidLt : idN < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hbaseEq : baseBv.toNat = idN * fstr)
    (hfsLen : fs.length = maxFacts * fstr) (hm1 : (array64 facts fs ⋆ R) m1)
    (hFail : Q (0#64, ()) m1) (hExit : (∀ u, u < nVars → fs.getD (idN * fstr + 1 + (2 + u) * ss +
      1) 0#64 = 0#64) → wp Γ Q X exitExpr m1) :
    wp Γ Q X (unZeroLoopSlice facts nVarsBv ssBv baseBv exitExpr) m1 := by
  unfold unZeroLoopSlice
  refine bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe (d_true rfl) hml64 hssEq
    hfstrEq fun hssHi _ hmaxBnd _ _ => ?_
  have hbaseBnd : idN * fstr + fstr ≤ fs.length :=
    hfsLen.symm ▸ idx_mul_add_le idN maxFacts fstr hidLt
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun p mV =>
    mV = m1 ∧ p.1.toNat ≤ nVars ∧
      ∀ u, u < p.1.toNat → fs.getD (idN * fstr + 1 + (2 + u) * ss + 1) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m1
      ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨hmV, hvLe, hVZero⟩ hVRec; subst hmV; dsimp only [Blocks.get, id_eq]
  fguard => hvLt0 hvGe0
  · have hvLt : v.toNat < nVars := hnvEq ▸ hvLt0
    let slotOff := idN * fstr + 1 + (2 + v.toNat) * ss
    refine bn_slot_arith hssEq hfstrEq hmaxBnd hidLt hbaseBnd hvLt fun hslotBnd _ h8Lt _ _ _ => ?_
    have h2vSs := mul_2add_ss_toNat v ssBv ss (Nat.le_trans hvLe hnvLe) hssHi hssBv
    have hvsAddr := ptr_off_add3 facts baseBv (1 : BitVec 64) (((2 : BitVec 64) + v) * ssBv)
      (idN * fstr) 1 ((2 + v.toNat) * ss) hbaseEq rfl h2vSs h8Lt
    let sl := (fs.drop slotOff).take ss; have hslLen : sl.length = ss := take_drop_len hslotBnd
    have hmSl := sep_slice_out_at (m := mV) (sl := sl) hslotBnd hvsAddr hm1
    clear hm1; fsteps_straight
    have h1Lt : 1 < sl.length := hslLen.symm ▸ hssEq.symm ▸ lt1_ge2 (Nat.le_add_left 2 maxLimbs)
    refine wp_load_u64_imm_elem 1 hmSl h1Lt ?_
    fguard_ok hFail => h0
    have hfs1 : fs.getD (slotOff + 1) 0#64 = 0#64 := by
      rw [getD0_eq_getElem fs (slotOff + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
        (hslLen ▸ h1Lt) slotOff) hslotBnd)]
      simpa only [sl, List.getElem_take, List.getElem_drop] using h0
    have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
      bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hvLt) hnvLe)
        (by decide))
    fsteps_straight
    refine hVRec (v + 1#64, ()) mV (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      ⟨rfl, hv1 ▸ hvLt, fun u hu => ?_⟩
    have hu' : u < v.toNat + 1 := hv1 ▸ hu
    by_cases heq : u = v.toNat
    · subst heq; exact hfs1
    · exact hVZero u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (hnvEq ▸ hvGe0)
    exact hExit (fun u hu => hVZero u (hvEq.symm ▸ hu))
private theorem lia_unsat_bn_contra {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    {facts tmp dPtr cPtr tmp1Ptr kind : BitVec 64} {fs ts : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {nVars maxFacts maxLimbs ss fstr cap idN : Nat} {Jend : Cont []}
    (_hnvLe : nVars ≤ 4096) (_hml1 : 1 ≤ maxLimbs) (_hml64 : maxLimbs ≤ 64)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hcapEq : cap = 2 * maxLimbs + 2) (hidLt : idN < maxFacts) (_hmfLe : maxFacts ≤ 4096)
    (hfsLen : fs.length = maxFacts * fstr) (htsLen : ts.length = 6 * (cap + 2))
    (hdAddr : dPtr = facts + BitVec.ofNat 64 (8 * (idN * fstr + 1)))
    (hcAddr : cPtr = facts + BitVec.ofNat 64 (8 * (idN * fstr + 1 + ss)))
    (htmp1Eq : tmp1Ptr = tmp + BitVec.ofNat 64 (8 * (cap + 2)))
    (hDWf : sbnSlotWf fs (idN * fstr + 1) maxLimbs)
    (hCWf : sbnSlotWf fs (idN * fstr + 1 + ss) maxLimbs)
    (hFactKind : (decodeBnFact fs nVars ss fstr idN).kind = kind.toNat)
    (hCoeffsZero : ∀ u (hu : u < (decodeBnFact fs nVars ss fstr idN).coeffs.length),
      (decodeBnFact fs nVars ss fstr idN).coeffs[u]'hu = 0)
    (hm1 : (array64 facts fs ⋆ array64 tmp ts ⋆ R) m1)
    (hFail : ∀ ts' m', ts'.length = ts.length → (array64 facts fs ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m')
    (hJend : ∀ ts' mJ, ts'.length = ts.length → (array64 facts fs ⋆ array64 tmp ts' ⋆ R) mJ →
      (∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx) → Jend () mJ) :
    wp Γ Q X (unContraSub tmp kind dPtr cPtr tmp1Ptr (Jend, ())) m1 := by
  unfold unContraSub
  let dOff := idN * fstr + 1; let cOff := idN * fstr + 1 + ss; let tstr := cap + 2
  have h2ssLe : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (Nat.le_add_left 2 nVars)
  have hbaseBnd : idN * fstr + fstr ≤ fs.length :=
    hfsLen.symm ▸ idx_mul_add_le idN maxFacts fstr hidLt
  have hdcBnd : dOff + 2 * ss ≤ fs.length :=
    Nat.le_trans (Nat.add_assoc (idN * fstr) 1 (2 * ss) ▸ Nat.add_le_add_left
      (hfstrEq.symm ▸ Nat.add_le_add_left h2ssLe 1) _) hbaseBnd
  have hdBnd : dOff + ss ≤ fs.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left ss (d_true rfl)) dOff) hdcBnd
  have hcBnd : cOff + ss ≤ fs.length := by
    dsimp only [cOff]; rw [Nat.add_assoc dOff ss ss, ← Nat.two_mul]; exact hdcBnd
  let dcSl := (fs.drop dOff).take (2 * ss); let dSl := dcSl.take ss; let cSl := dcSl.drop ss
  have hdcLen : dcSl.length = 2 * ss := take_drop_len hdcBnd
  have hdSlEq : dSl = (fs.drop dOff).take ss := by
    dsimp only [dSl, dcSl]; rw [List.take_take,
      Nat.min_eq_left (Nat.le_mul_of_pos_left ss (d_true rfl : 0 < 2))]
  have hcSlEq : cSl = (fs.drop cOff).take ss := by
    apply List.ext_getElem
    · rw [List.length_drop, hdcLen, Nat.two_mul, Nat.add_sub_cancel, take_drop_len hcBnd]
    · intro k hk1 _
      have hk : k < ss := by
        rw [List.length_drop, hdcLen, Nat.two_mul, Nat.add_sub_cancel] at hk1; exact hk1
      simp only [cSl, dcSl, List.getElem_drop, List.getElem_take]
      congr 1; exact (Nat.add_assoc dOff ss k).symm
  have hdSlLen : dSl.length = ss := hdSlEq ▸ take_drop_len hdBnd
  have hcSlLen : cSl.length = ss := hcSlEq ▸ take_drop_len hcBnd
  let FSf := sliceRest facts fs dOff (2 * ss)
  have hdcSplit : array64 facts fs = (array64 dPtr dSl ⋆ array64 cPtr cSl ⋆ FSf) := by
    dsimp only [FSf]; unfold sliceRest
    rw [array64_slice_out facts fs dOff (2 * ss) hdcBnd,
      array64_split_at _ dcSl ss (hdcLen.symm ▸ Nat.le_mul_of_pos_left ss (d_true rfl)),
      hdAddr, hcAddr]
    have ha : facts + BitVec.ofNat 64 (8 * dOff) + BitVec.ofNat 64 (8 * ss) =
        facts + BitVec.ofNat 64 (8 * cOff) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; exact (Nat.mul_add 8 dOff ss).symm
    rw [ha]
  have hFail1 : Q (0#64, ()) m1 := hFail ts m1 rfl hm1
  have hReM1 : ∀ (hC : ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx), Jend () m1 :=
    fun hC => hJend ts m1 rfl hm1 hC
  have hmDC : (array64 dPtr dSl ⋆ (array64 cPtr cSl ⋆ (FSf ⋆ array64 tmp ts ⋆ R))) m1 := by
    have h1 := hm1; rw [hdcSplit] at h1; exact s_csp h1
  have hmCD := s3_sw hmDC
  have hssGe2 : 2 ≤ ss := hssEq ▸ Nat.le_add_left 2 maxLimbs
  have hd0Lt : 0 < dSl.length := hdSlLen.symm ▸ lt0_ge2 hssGe2
  have hd1Lt : 1 < dSl.length := hdSlLen.symm ▸ lt1_ge2 hssGe2
  have hc0Lt : 0 < cSl.length := hcSlLen.symm ▸ lt0_ge2 hssGe2
  have hc1Lt : 1 < cSl.length := hcSlLen.symm ▸ lt1_ge2 hssGe2
  have hdG : ∀ n (hn : n < ss), dSl.getD n 0#64 = fs.getD (dOff + n) 0#64 := fun n hn => by
    rw [getD0_eq_getElem dSl n (hdSlLen.symm ▸ hn),
      getD0_eq_getElem fs (dOff + n) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hn dOff) hdBnd)]
    simp only [hdSlEq, List.getElem_take, List.getElem_drop]
  have hcG : ∀ n (hn : n < ss), cSl.getD n 0#64 = fs.getD (cOff + n) 0#64 := fun n hn => by
    rw [getD0_eq_getElem cSl n (hcSlLen.symm ▸ hn),
      getD0_eq_getElem fs (cOff + n) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hn cOff) hcBnd)]
    simp only [hcSlEq, List.getElem_take, List.getElem_drop]
  have hd0 : dSl.getD 0 0#64 = fs.getD dOff 0#64 :=
    by simpa only [Nat.add_zero] using hdG 0 (lt0_ge2 hssGe2)
  have hd1 : dSl.getD 1 0#64 = fs.getD (dOff + 1) 0#64 := hdG 1 (lt1_ge2 hssGe2)
  have hc0 : cSl.getD 0 0#64 = fs.getD cOff 0#64 :=
    by simpa only [Nat.add_zero] using hcG 0 (lt0_ge2 hssGe2)
  have hc1 : cSl.getD 1 0#64 = fs.getD (cOff + 1) 0#64 := hcG 1 (lt1_ge2 hssGe2)
  have hZeroD : ∀ u, u < nVars → (decodeBnFact fs nVars ss fstr idN).coeffs.getD u 0 = 0 :=
    fun u hu => by
    have hl : (decodeBnFact fs nVars ss fstr idN).coeffs.length = nVars := by simp [decodeBnFact]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hu), Option.getD_some]
    exact hCoeffsZero u (hl.symm ▸ hu)
  let C : GrindScalarCoeff := .bigNum nVars maxFacts 0 maxLimbs ss fstr cap 0
  fguard => hk0 _
  · fsteps_straight; refine wp_load_u64_imm 0 hmCD hc0Lt ?_
    fguard_ok hFail1 => hc0z0; have hc0z := hc0.symm.trans hc0z0
    fsteps_straight; refine wp_load_u64_imm 1 hmCD hc1Lt ?_
    fguard_ok hFail1 => hc1ne0; have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := hc1.symm ▸ hc1ne0
    fsteps_straight; exact hReM1 (C.unsat_fact_contra fs idN hZeroD
      (Or.inl ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk0]; rfl,
        decodeSbnAt_pos_of_wf fs cOff maxLimbs hCWf hc0z hc1ne⟩))
  · refine wp_join_tup _ _ (fun _ mJ => ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
      (array64 facts fs ⋆ array64 tmp ts' ⋆ R) mJ ∧ ∀ ctx,
      ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx)
      (fun _ mJ ⟨ts', hl, hm', hc⟩ => hJend ts' mJ hl hm' hc) ?_
    intro Jend1 hJend1; fguard => hk1 _
    · fsteps_straight; refine wp_load_u64_imm 1 hmCD hc1Lt ?_
      fguard_ok hFail1 => hc1ne0; have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := hc1.symm ▸ hc1ne0
      fsteps_straight; exact hJend1 () m1 ⟨ts, rfl, hm1, C.unsat_fact_contra fs idN hZeroD
        (Or.inr (Or.inl ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk1]; rfl,
          decodeSbnAt_ne_zero_of_wf fs cOff maxLimbs hCWf hc1ne⟩))⟩
    · fguard => hk2 _
      · fsteps_straight; refine wp_load_u64_imm 0 hmDC hd0Lt ?_
        fguard_ok hFail1 => hd0z0; have hd0z := hd0.symm.trans hd0z0
        fsteps_straight; refine wp_load_u64_imm 1 hmDC hd1Lt ?_
        fguard_ok hFail1 => hd1ne0; have hd1ne : fs.getD (dOff + 1) 0#64 ≠ 0#64 := hd1.symm ▸ hd1ne0
        fsteps_straight; refine wp_load_u64_imm 1 hmCD hc1Lt ?_
        fguard_ok hFail1 => hc1ne0; have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := hc1.symm ▸ hc1ne0
        have hdSlWf : sbnSlotWf dSl 0 maxLimbs :=
          hdSlEq ▸ sbnSlotWf_slice_of fs dOff maxLimbs ss hssEq hdBnd hDWf
        have hdLenLe : (fs.getD (dOff + 1) 0#64).toNat ≤ maxLimbs := hDWf.2.2.1
        have hcLenLe : (fs.getD (cOff + 1) 0#64).toNat ≤ maxLimbs := hCWf.2.2.1
        have hd1Pos := bv64_toNat_pos_of_ne hd1ne; have hc1Pos := bv64_toNat_pos_of_ne hc1ne
        refine with_tmp_split6 (tmp := tmp) (m := m1) htsLen (R := array64 dPtr dSl ⋆
            array64 cPtr cSl ⋆ FSf ⋆ R) (s_ct hmDC)
          fun t0 t1 t2 t3 t4 t5 ht0L ht1L ht2L ht3L ht4L ht5L hm6 => ?_
        clear hmDC hmCD hm1
        let T25 := array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
          array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
          array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
          array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5
        have hmDiv : (array64 (cPtr + 16#64) (cSl.drop 2) ⋆ array64 (dPtr + 16#64) (dSl.drop 2) ⋆
            array64 tmp t0 ⋆ array64 tmp1Ptr t1 ⋆ (array64 cPtr (cSl.take 2) ⋆
            array64 dPtr (dSl.take 2) ⋆ T25 ⋆ FSf ⋆ R)) m1 := by
          rw [htmp1Eq]; have h1 := hm6
          rw [sbnSlot_split2 dPtr dSl (hdSlLen.symm ▸ hssGe2),
            sbnSlot_split2 cPtr cSl (hcSlLen.symm ▸ hssGe2)] at h1
          clear hm6; dsimp only [T25]; exact s_cdi h1
        clear hm6
        have hdMsb : (dSl.drop 2)[(fs.getD (dOff + 1) 0#64).toNat - 1]! ≠ 0#64 := by
          have h2 := (sbnSlot_msb_nz dSl maxLimbs hdSlWf (bv64_pos_of_ne0 (hd1.symm ▸ hd1ne))).1
          rwa [hd1] at h2
        fsteps_straight
        refine wp_load_u64_imm 1 (s_cc1 hmDiv)
          (by rw [List.length_take_of_le (hcSlLen.symm ▸ hssGe2)]; exact d_true rfl) ?_
        fsteps_straight
        refine wp_load_u64_imm 1 (s_cd1 hmDiv)
          (by rw [List.length_take_of_le (hdSlLen.symm ▸ hssGe2)]; exact d_true rfl) ?_
        have hcTake1 : (cSl.take 2).getD 1 0#64 = fs.getD (cOff + 1) 0#64 := by
          have h1 : 1 < (cSl.take 2).length := by
            rw [List.length_take_of_le (hcSlLen.symm ▸ hssGe2)]; exact d_true rfl
          rw [getD0_eq_getElem _ 1 h1, List.getElem_take, ← getD0_eq_getElem cSl 1 hc1Lt, hc1]
        have hdTake1 : (dSl.take 2).getD 1 0#64 = fs.getD (dOff + 1) 0#64 := by
          have h1 : 1 < (dSl.take 2).length := by
            rw [List.length_take_of_le (hdSlLen.symm ▸ hssGe2)]; exact d_true rfl
          rw [getD0_eq_getElem _ 1 h1, List.getElem_take, ← getD0_eq_getElem dSl 1 hd1Lt, hd1]
        have hmlLeTstr : maxLimbs ≤ tstr :=
          Nat.le_trans (Nat.le_mul_of_pos_left maxLimbs (d_true rfl))
            (Nat.le_trans (hcapEq ▸ Nat.le_add_right _ 2) (Nat.le_add_right cap 2))
        apply wp_call_of_spec; apply hDivMod
        dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨cSl.drop 2, dSl.drop 2, t0, t1, array64 cPtr (cSl.take 2) ⋆
            array64 dPtr (dSl.take 2) ⋆ T25 ⋆ FSf ⋆ R,
          hcTake1.symm ▸ hc1Pos, hdTake1.symm ▸ hd1Pos,
          by rw [hcTake1, List.length_drop, hcSlLen, hssEq, Nat.add_sub_cancel]; exact hcLenLe,
          by rw [hdTake1, List.length_drop, hdSlLen, hssEq, Nat.add_sub_cancel]; exact hdLenLe,
          by rw [hcTake1, ht0L]; exact Nat.le_trans hcLenLe hmlLeTstr,
          by rw [hdTake1, ht1L]; exact Nat.le_trans hdLenLe hmlLeTstr,
          hdTake1.symm ▸ hdMsb, hmDiv, fun t0' t1' m2 ht0'L ht1'L _ hremVal hm2 => ?_⟩
        have hremVal' : limbsVal (t1'.take (fs.getD (dOff + 1) 0#64).toNat) =
            limbsVal ((fs.drop (cOff + 2)).take (fs.getD (cOff + 1) 0#64).toNat) %
            limbsVal ((fs.drop (dOff + 2)).take (fs.getD (dOff + 1) 0#64).toNat) := by
          rw [hcTake1, hdTake1,
            take_drop2_slice hcSlEq (hssEq ▸ Nat.add_le_add_right hcLenLe 2) hcBnd,
            take_drop2_slice hdSlEq (hssEq ▸ Nat.add_le_add_right hdLenLe 2) hdBnd] at hremVal
          exact hremVal
        fsteps_straight
        refine wp_load_u64_imm 1 (s_cd1 hm2)
          (by rw [List.length_take_of_le (hdSlLen.symm ▸ hssGe2)]; exact d_true rfl) ?_
        apply wp_call_of_spec; apply hTrim
        dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨t1', array64 (cPtr + 16#64) (cSl.drop 2) ⋆ array64 (dPtr + 16#64) (dSl.drop 2) ⋆
            array64 tmp t0' ⋆ array64 cPtr (cSl.take 2) ⋆ array64 dPtr (dSl.take 2) ⋆ T25 ⋆ FSf ⋆ R,
          by rw [hdTake1, ht1'L, ht1L]; exact Nat.le_trans hdLenLe hmlLeTstr, s_ct1 hm2, ?_⟩
        let ts' := t0' ++ t1' ++ t2 ++ t3 ++ t4 ++ t5
        have hts'Len : ts'.length = ts.length :=
          (list_len6_eq (ht0'L.trans ht0L) (ht1'L.trans ht1L) ht2L ht3L ht4L ht5L).trans htsLen.symm
        have hm2Re : (array64 facts fs ⋆ array64 tmp ts' ⋆ R) m2 := by
          have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
          rw [h16, htmp1Eq] at hm2; dsimp only [T25] at hm2
          have h1 := bn_tmp_rejoin6_sep (tmp := tmp) (t0 := t0') (t1 := t1') (t2 := t2) (t3 := t3)
            (t4 := t4) (t5 := t5) (m := m2)
            (ht0'L.trans ht0L) (ht1'L.trans ht1L) ht2L ht3L ht4L ht5L (s_cdo hm2)
          rw [← sbnSlot_split2 dPtr dSl (hdSlLen.symm ▸ hssGe2),
            ← sbnSlot_split2 cPtr cSl (hcSlLen.symm ▸ hssGe2)] at h1
          have h2 := s_cre h1; rw [← hdcSplit] at h2; exact s3_u h2
        clear hm2
        fguard_split _, htrNe => exact hFail ts' m2 hts'Len hm2Re
        rw [hdTake1] at htrNe
        have hremNe0 : limbsVal (t1'.take (fs.getD (dOff + 1) 0#64).toNat) ≠ 0 := fun h0 =>
          htrNe (congrArg (BitVec.ofNat 64)
            ((trimLenLoop_eq_zero_iff t1' _
              (ht1'L.symm ▸ ht1L.symm ▸ Nat.le_trans hdLenLe hmlLeTstr)).mpr h0))
        rw [hremVal'] at hremNe0; fsteps_straight
        exact hJend1 () m2 ⟨ts', hts'Len, hm2Re, C.unsat_fact_contra fs idN hZeroD
          (Or.inr (Or.inr ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk2]; rfl,
            decodeSbnAt_pos_of_wf fs dOff maxLimbs hDWf hd0z hd1ne,
            decodeSbnAt_not_dvd_of_mod_ne fs dOff cOff hd0z hremNe0⟩))⟩
      · fsteps_straight; exact hFail1
private theorem lia_unsat_bn_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {mPtr facts bstack : BitVec 64}
    {ms ms1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr idN : Nat} {spBv fstrBv : BitVec 64}
    (hms1Len : ms1.length = 16) (hnvLe : nVars ≤ 4096) (_hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hspPos : 0 < sp) (hspLe : sp ≤ maxDepth) (hmdLe : maxDepth ≤ 256) (hidLt : idN < nFacts)
    (hnfLe : nFacts ≤ maxFacts) (hmfLe : maxFacts ≤ 4096) (hspBv : spBv = ms.getD 3 0#64)
    (hspVal : sp = (ms.getD 3 0#64).toNat) (hfstrBv : fstrBv.toNat = fstr)
    (hfsLen : fs.length = maxFacts * fstr) (hbsLen : bs.length = maxDepth * (fstr + 1))
    (hFsWf : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i)
    (hBsWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hBsLt : ∀ j, j < sp → (bs.getD (j * (fstr + 1)) 0#64).toNat < nFacts)
    (hContra : ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx)
    (hmJ : (array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) mJ)
    (hDone : ∀ (savedNBv : BitVec 64) (mp3 fs' : List (BitVec 64)) (m3 : Mem 64),
      savedNBv = bs.getD ((sp - 1) * (fstr + 1)) 0#64 → savedNBv.toNat < nFacts → mp3.length = 16 →
      fs'.length = fs.length → (array64 mPtr mp3 ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m3 →
      mp3 = (ms1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) → (∀ i, i < savedNBv.toNat + 1 →
      bnFactSlotsWf fs' nVars maxLimbs ss fstr i) → (∀ ctx, BStackWf nFacts (decodeBnBStack bs nVars
      ss fstr maxDepth) sp ∧ StackInv ctx (decodeBnFacts fs nVars ss fstr maxFacts) nFacts
      (decodeBnBStack bs nVars ss fstr maxDepth) sp → BStackWf (savedNBv.toNat + 1) (decodeBnBStack
      bs nVars ss fstr maxDepth) (sp - 1) ∧ StackInv ctx (decodeBnFacts fs' nVars ss fstr maxFacts)
      (savedNBv.toNat + 1) (decodeBnBStack bs nVars ss fstr maxDepth) (sp - 1)) → Q (1#64, ()) m3) :
    wp Γ Q X (unPopLoadSub mPtr facts bstack fstrBv (spBv - 1#64)
      ((spBv - 1#64) * (fstrBv + 1#64))
      (bstack + ((spBv - 1#64) * (fstrBv + 1#64)) * 8#64)) mJ := by
  unfold unPopLoadSub
  refine bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq
    hfstrEq fun _ hfstrHi hmaxFBnd hmaxBBnd _ => ?_
  have hsp1Lt : sp - 1 < maxDepth :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (by decide : 0 < 1)) hspLe
  have hnspEq : (spBv - 1#64).toNat = sp - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hspBv, ← hspVal]; exact hspPos),
      hspBv, ← hspVal]; rfl
  have hbstrEq : (fstrBv + 1#64).toNat = fstr + 1 :=
    (bv64_add1_toNat fstrBv (hfstrBv.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hfstrHi 1)
      (by decide))).trans (by rw [hfstrBv])
  have hbbLt30 : (sp - 1) * (fstr + 1) < 2 ^ 30 := nat_le_of_mul_lt hsp1Lt hmaxBBnd
  have hbbEq : ((spBv - 1#64) * (fstrBv + 1#64)).toNat = (sp - 1) * (fstr + 1) := by
    rw [BitVec.toNat_mul, hnspEq, hbstrEq, Nat.mod_eq_of_lt (Nat.lt_trans hbbLt30 (by decide))]
  have hbbBnd : (sp - 1) * (fstr + 1) + (fstr + 1) ≤ bs.length :=
    hbsLen.symm ▸ idx_mul_add_le (sp - 1) maxDepth (fstr + 1) hsp1Lt
  have hbb0Lt : (sp - 1) * (fstr + 1) < bs.length := nat_lt_of_add_le hbbBnd (Nat.succ_pos _)
  have hmJB := s4_3 hmJ
  refine wp_load_u64_getD hmJB
    (by change bstack + _ * (8 : BitVec 64) = _; rw [bv64_mul8_eq, hbbEq]) hbb0Lt ?_
  let savedNBv := bs.getD ((sp - 1) * (fstr + 1)) 0#64
  have hsnLt : savedNBv.toNat < nFacts := hBsLt (sp - 1) (Nat.sub_lt hspPos (by decide : 0 < 1))
  have hsnLtMax : savedNBv.toNat < maxFacts := Nat.lt_of_lt_of_le hsnLt hnfLe
  let dstOff := savedNBv.toNat * fstr; let srcOff := (sp - 1) * (fstr + 1) + 1
  have hdstLt32 : dstOff < 2 ^ 32 := nat_le_of_mul_lt hsnLtMax hmaxFBnd
  have hdstEq : (savedNBv * fstrBv).toNat = dstOff := by
    rw [BitVec.toNat_mul, hfstrBv, Nat.mod_eq_of_lt (Nat.lt_trans hdstLt32 (by decide))]
  have hdstBnd : dstOff + fstr ≤ fs.length :=
    hfsLen.symm ▸ idx_mul_add_le savedNBv.toNat maxFacts fstr hsnLtMax
  have hsrcBnd : srcOff + fstr ≤ bs.length := by
    dsimp only [srcOff]; rw [Nat.add_assoc, Nat.add_comm 1 fstr]; exact hbbBnd
  have hdstAddr := ptr_off_add1 facts (savedNBv * fstrBv) dstOff hdstEq
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt hdstLt32)) (by decide))
  have hsrcAddr := ptr_off_add2 bstack ((spBv - 1#64) * (fstrBv + 1#64)) (1 : BitVec 64)
    ((sp - 1) * (fstr + 1)) 1 hbbEq rfl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8
      (Nat.add_le_add_right (Nat.le_of_lt hbbLt30) 1)) (by decide))
  let dstSl := (fs.drop dstOff).take fstr; let srcSl := (bs.drop srcOff).take fstr
  have hdstSlLen := take_drop_len hdstBnd; have hsrcSlLen := take_drop_len hsrcBnd
  have hmSp : (array64 (facts + (savedNBv * fstrBv) * (8 : BitVec 64)) dstSl ⋆
      array64 (bstack + ((spBv - 1#64) * (fstrBv + 1#64)) * (8 : BitVec 64) +
        (1 : BitVec 64) * (8 : BitVec 64)) srcSl ⋆ (sliceRest facts fs dstOff fstr ⋆
        sliceRest bstack bs srcOff fstr ⋆ array64 mPtr ms1 ⋆ R)) mJ :=
    s4_po2 (sep_slice_out_at (m := mJ) (sl := srcSl) hsrcBnd hsrcAddr
      (s4_po1 (sep_slice_out_at (m := mJ) (sl := dstSl) hdstBnd hdstAddr (s4_2 hmJ))))
  clear hmJB hmJ; fsteps_straight; apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨dstSl, srcSl, sliceRest facts fs dstOff fstr ⋆ sliceRest bstack bs srcOff fstr ⋆
    array64 mPtr ms1 ⋆ R, by rw [hfstrBv, hdstSlLen]; exact Nat.le_refl _,
    by rw [hfstrBv, hsrcSlLen]; exact Nat.le_refl _, hmSp, ?_⟩
  intro m2 hm2
  have hcopyEq : srcSl.take fstrBv.toNat ++ dstSl.drop fstrBv.toNat = srcSl := by
    rw [hfstrBv, List.take_of_length_le (hsrcSlLen.symm ▸ Nat.le_refl _),
      List.drop_eq_nil_of_le (hdstSlLen.symm ▸ Nat.le_refl _), List.append_nil]
  let fs' := fs.take dstOff ++ srcSl ++ fs.drop (dstOff + fstr)
  have hfs'Len := list_splice_length fs srcSl dstOff fstr hdstBnd hsrcSlLen
  have hm2Re : (array64 mPtr ms1 ⋆ (array64 facts fs' ⋆ array64 bstack bs ⋆ R)) m2 := by
    rw [hcopyEq] at hm2
    exact s4_pdn (sep_slice_back_at (m := m2) (sl := srcSl) hsrcBnd hsrcAddr
      (s4_pi2 (sep_slice_in_at (m := m2) (ys := srcSl) hdstBnd hsrcSlLen hdstAddr (s4_pi1 hm2))))
  clear hm2; fsteps_straight
  refine wp_store_u64_imm 1 hm2Re (hms1Len ▸ d_true rfl) fun mm2 hmm2 => ?_
  fsteps_straight
  refine wp_store_u64_imm 3 hmm2
    (by rw [List.length_set, hms1Len]; exact d_true rfl) fun mm3 hmm3 => ?_
  fsteps_straight
  have hCopyGet : ∀ k, k < fstr → fs'.getD (dstOff + k) 0#64 = bs.getD (srcOff + k) 0#64 :=
    fun k hk => by
    rw [list_splice_getD_mid fs srcSl dstOff fstr k hdstBnd hsrcSlLen hk,
      getD0_eq_getElem srcSl k (hsrcSlLen.symm ▸ hk),
      getD0_eq_getElem bs (srcOff + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk srcOff) hsrcBnd)]
    simp only [srcSl, List.getElem_take, List.getElem_drop]
  rcases bnFact_of_frame_copy fs' bs nVars maxLimbs ss fstr savedNBv.toNat (sp - 1) hssEq hfstrEq
    (hfs'Len.symm ▸ hdstBnd) (hBsWf (sp - 1) (Nat.sub_lt hspPos (d_true rfl))) hCopyGet with
    ⟨hNewWf, hNewDec⟩
  have hKeep := bnFact_splice_keep fs fs srcSl nVars maxLimbs ss fstr savedNBv.toNat
    dstOff fstr hssEq hfstrEq hdstBnd hsrcSlLen (Nat.le_refl _)
    (fun i hi => hFsWf i (Nat.lt_trans hi hsnLt)) (fun _ _ => rfl)
  refine hDone savedNBv _ fs' mm3 rfl hsnLt
    ((List.length_set ..).trans ((List.length_set ..).trans hms1Len)) hfs'Len (s4_f1 hmm3) rfl
    (fun i hi => if hlt : i < savedNBv.toNat then hKeep.1 i hlt else
      (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt)) ▸ hNewWf)
    fun ctx ⟨hwf0, hinv0⟩ => by
      let C : GrindScalarCoeff := .bigNum nVars maxFacts maxDepth maxLimbs ss fstr 0 0
      have hSavedN : (C.decodeFrame bs (sp - 1)).savedN = savedNBv.toNat := rfl
      exact (C.unsat_pop_sem ctx fs fs' bs nFacts sp idN savedNBv.toNat hspPos hspLe hidLt hnfLe
        hsnLtMax hSavedN (hContra ctx) hKeep.2 hNewDec
        (fun i hi => if hlt : i < savedNBv.toNat then hKeep.1 i hlt else
          (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt)) ▸ hNewWf)
        ⟨hFsWf, hBsWf, hwf0, hinv0⟩).2.2

/-- WP soundness of `lia_unsat_bn(cert, cwords, meta, facts, bstack, tmp)`. -/
public theorem lia_unsat_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, liaUnsatBnSpec xs m Q X → Func.wp Γ lia_unsat_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, tmp, ⟨⟩⟩ m Q X hSpec
  fsplit_wp unPrologueSlice_eq
  refine wp_let_tail fun kZero hkZero => ?_
  unfold unPrologueSlice
  rcases hSpec with ⟨cs, ms, fs, bs, ts, R, hS1⟩
  have hcwords := hS1.1; have hcsLt := hS1.2.1; have hcfg := hS1.2.2.1; have hnfLe := hS1.2.2.2.1
  have hS2 := and_drop4 hS1; have hspLe := hS2.1; have hoffLe := hS2.2.1
  have hfsLen := hS2.2.2.1; have hbsLen := hS2.2.2.2.1
  have hS3 := and_drop4 hS2; have htsLen := hS3.1; have hFsWf := hS3.2.1
  have hBsWf := hS3.2.2.1; have hBsBnd := hS3.2.2.2.1
  have hS4 := and_drop4 hS3; have hm := hS4.1; have hQ := hS4.2
  have hmsLen := hcfg.1; have hml1 := hcfg.2.1; have hml64 := hcfg.2.2.1; have hnvLe := hcfg.2.2.2.1
  have hC2 := and_drop4 hcfg; have hmfLe := hC2.1; have hmdLe := hC2.2.1
  have hC3 := and_drop4 hC2; have hssEq := hC3.1; have hfstrEq := hC3.2.1; have hcapEq := hC3.2.2.1
  clear hS1 hS2 hS3 hS4 hcfg hC2 hC3
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat; let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat; let tstr := cap + 2
  refine bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq
    hfstrEq fun _ _ hmaxFBnd _ _ => ?_
  have hFail0 : ∀ (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      fs'.length = fs.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ array64 tmp ts'
        ⋆ R) m' → Q (0#64, ()) m' := fun ms' fs' ts' m' hml hfl htl hm' =>
    hQ 0#64 ms' fs' ts' m' (Or.inl rfl) hml hfl htl hm'
      (fun h => absurd h (d_true rfl)) (fun h => absurd h (d_true rfl))
  have hmM := s6_2 hm
  have hmC := s6_1 hm
  refine wp_ld_meta7 hmM hmsLen ?_
  fguard_ok (hFail0 ms fs ts m hmsLen rfl rfl hm) => hoffLt0
  have hoffLt : (ms.getD 10 0#64).toNat < cs.length := hcwords ▸ hoffLt0
  fsteps_straight; refine wp_load_u64_addr hmC (by dsimp only; rw [bv64_mul8_eq]) hoffLt ?_
  fsteps_straight
  refine wp_store_u64_imm 10 hmM (hmsLen ▸ d_true rfl) fun m1 hm1 => ?_
  let ms1 := ms.set 10 (ms.getD 10 0#64 + 1#64)
  have hms1Len : ms1.length = 16 := (List.length_set ..).trans hmsLen
  let idBv := cs[(ms.getD 10 0#64).toNat]'hoffLt
  fguard_ok (hFail0 ms1 fs ts m1 hms1Len rfl rfl (s6_f2 hm1)) => hidLt
  have hidLtMax : idBv.toNat < maxFacts := Nat.lt_of_lt_of_le hidLt hnfLe
  have hbaseLt32 : idBv.toNat * fstr < 2 ^ 32 := nat_le_of_mul_lt hidLtMax hmaxFBnd
  have hbaseEq : (idBv * ms.getD 7 0#64).toNat = idBv.toNat * fstr := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_trans hbaseLt32 (by decide))]
  have hbaseBnd : idBv.toNat * fstr + fstr ≤ fs.length :=
    hfsLen.symm ▸ idx_mul_add_le idBv.toNat maxFacts fstr hidLtMax
  have hb0Lt : idBv.toNat * fstr < fs.length := nat_lt_of_add_le hbaseBnd (by
    dsimp only [fstr]; rw [hfstrEq]; exact Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left (by decide)))
  have hm1F := s6_23 hm1
  fsteps_straight
  generalize hbaseV : idBv * ms.getD 7 0#64 = baseBv at hbaseEq ⊢
  refine wp_load_u64_getD hm1F (by dsimp only; rw [bv64_mul8_eq, hbaseEq]) hb0Lt ?_
  let kind := fs.getD (idBv.toNat * fstr) 0#64
  have hIdWf := hFsWf idBv.toNat hidLt
  have hDWf : sbnSlotWf fs (idBv.toNat * fstr + 1) maxLimbs := by
    simpa only [Nat.zero_mul,
      Nat.add_zero] using hIdWf 0 (Nat.add_comm nVars 2 ▸ Nat.lt_add_right _ (by decide))
  have hCWf : sbnSlotWf fs (idBv.toNat * fstr + 1 + ss) maxLimbs := by
    simpa only [Nat.one_mul] using hIdWf 1 (Nat.add_comm nVars 2 ▸ Nat.lt_add_right _ (by decide))
  rw [← hkZero]; clear hkZero
  change wp Γ Q X (unZeroLoopSlice _ _ _ _ (unAfterZeroSlice _ _ _ _ _
    (fun t1P J => unContraSub _ _ _ _ t1P J)
    (fun s1 bb pa => unPopLoadSub _ _ _ _ s1 bb pa))) m1
  refine lia_unsat_bn_zero_loop (R := array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 bstack bs ⋆
      array64 tmp ts ⋆ R) (nVarsBv := ms.getD 0 0#64) (baseBv := baseBv) (ssBv := ms.getD 6 0#64)
    rfl hnvLe hml1 hml64 hssEq rfl hfstrEq hidLtMax hmfLe hbaseEq hfsLen hm1F
    (hFail0 ms1 fs ts m1 hms1Len rfl rfl (s6_f2 hm1)) ?_
  intro hVZero
  have hCoeffsZero : ∀ u (hu : u < (decodeBnFact fs nVars ss fstr idBv.toNat).coeffs.length),
      (decodeBnFact fs nVars ss fstr idBv.toNat).coeffs[u]'hu = 0 := fun u hu => by
    simp only [decodeBnFact, List.getElem_map, List.getElem_range]
    exact decodeSbnAt_zero_of_len_zero fs _ (hVZero u (by
      simpa only [decodeBnFact, List.length_map, List.length_range] using hu))
  have hFactKind : (decodeBnFact fs nVars ss fstr idBv.toNat).kind = kind.toNat := rfl
  unfold unAfterZeroSlice; fsteps_straight
  refine wp_join_tup _ _ (fun _ mJ => ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
    (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ array64 tmp ts' ⋆
      R) mJ ∧
    ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idBv.toNat).holds ctx) ?_ ?_
  · rintro ⟨⟩ mJ ⟨ts', hts'Len, hmJ, hContra⟩
    fguard => hspEq0 hspNe0
    · fsteps_straight
      have hsp0 : sp = 0 := by dsimp only [sp]; rw [hspEq0]; rfl
      refine hQ 2#64 ms1 fs ts' mJ (Or.inr (Or.inr rfl)) hms1Len rfl hts'Len hmJ
        (fun h => absurd h (by decide)) fun _ ctx hInv => by
          rw [GrindScalarCoeff.bnSemInv_eq] at hInv
          exact (GrindScalarCoeff.bigNum nVars maxFacts maxDepth maxLimbs ss fstr
            (ms.getD 8 0#64).toNat (ms.getD 9 0#64).toNat).unsat_root_sem ctx fs bs nFacts
            idBv.toNat hidLt hnfLe (hContra ctx) (hsp0 ▸ hInv)
    · have hspPos : 0 < sp := Nat.pos_of_ne_zero fun h0 => hspNe0 (BitVec.eq_of_toNat_eq h0)
      fsteps_straight
      refine lia_unsat_bn_pop hCopy (R := array64 cert cs ⋆ array64 tmp ts' ⋆ R) (ms := ms)
        (ms1 := ms1) (mJ := mJ) (spBv := ms.getD 3 0#64) (fstrBv := ms.getD 7 0#64) hms1Len hnvLe
        hml1 hml64 hssEq hfstrEq hspPos hspLe hmdLe hidLt hnfLe hmfLe rfl rfl rfl hfsLen hbsLen
        hFsWf hBsWf hBsBnd.1 hContra (s6_upi hmJ)
        fun savedNBv mp3 fs' m3 hsnEq hsnLt hmp3Len hfs'Len hm3 hmp3Eq hFsWf' hPopSem => ?_
      refine hQ 1#64 mp3 fs' ts' m3 (Or.inr (Or.inl rfl)) hmp3Len hfs'Len hts'Len (s6_upo hm3)
        (fun _ => ?_) (fun h => absurd h (by decide))
      rcases bn_meta_pop_set13 ms ms1 savedNBv hmsLen hms1Len
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hsnLt hnfLe) hmfLe)
        hspPos (fun k _ h10 => getD0_set_ne ms 10 k (ms.getD 10 0#64 + 1#64) h10) with
        ⟨_, hCfg, hmp1, hmp3s', hmp10'⟩
      rw [← hmp3Eq] at hCfg hmp1 hmp3s' hmp10'
      have hmp3s : (mp3.getD 3 0#64).toNat = sp - 1 :=
        Nat.eq_sub_of_add_eq hmp3s'
      have hmp10 : (mp3.getD 10 0#64).toNat = (ms.getD 10 0#64).toNat + 1 := by
        rw [hmp10', getD0_set_self ms 10 _ (hmsLen ▸ d_true rfl)]
        exact bv64_add1_toNat _ (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hoffLt) hcsLt)
          (d_true rfl))
      refine ⟨hCfg, hmp1.symm ▸ Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hsnLt hnfLe),
        hmp3s', hmp10.symm ▸ Nat.le_succ _, hmp10.symm ▸ hoffLt, hmp1 ▸ hFsWf', ?_,
        fun ctx ⟨_, hbwf, hBwf, hSinv⟩ => ?_⟩
      · rw [hmp1, hmp3s, hsnEq]
        exact (GrindScalarCoeff.bnBStackBounds_pop bs fstr nFacts sp hspPos hBsBnd).2
      unfold BnSemInv; dsimp only; rcases hCfg with ⟨_, hm0, hm2, hm4, hm5, hm6, hm7, _, _⟩
      rw [hm0, hm2, hm4, hm5, hm6, hm7, hmp1, hmp3s]
      exact ⟨hFsWf',
        fun j hj => hbwf j (Nat.lt_of_lt_of_le hj (Nat.sub_le sp 1)), hPopSem ctx ⟨hBwf, hSinv⟩⟩
  · intro Jend hJend
    have htstrLe : tstr ≤ 132 := by
      dsimp only [tstr, cap]; rw [hcapEq]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml64) 2) 2
    let tsBv := ms.getD 8 0#64 + (2 : BitVec 64)
    have htsBv : tsBv.toNat = tstr := bv64_add_k_toNat _ 2 (Nat.lt_of_le_of_lt htstrLe (d_true rfl))
    refine bn_c_slot_arith hssEq hfstrEq hmaxFBnd hidLtMax hbaseBnd fun _ hc8Lt _ _ _ _ => ?_
    exact lia_unsat_bn_contra hTrim hDivMod (R := array64 cert cs ⋆ array64 mPtr ms1 ⋆
        array64 bstack bs ⋆ R) hnvLe hml1 hml64 hssEq hfstrEq hcapEq hidLtMax hmfLe hfsLen htsLen
      (ptr_off_add2 facts baseBv (1 : BitVec 64) (idBv.toNat * fstr) 1 hbaseEq rfl
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ ss)) hc8Lt))
      (ptr_off_add3 facts baseBv (1 : BitVec 64) (ms.getD 6 0#64) (idBv.toNat * fstr) 1 ss
        hbaseEq rfl rfl hc8Lt)
      (ptr_off_add1 tmp tsBv tstr htsBv (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 htstrLe)
        (by decide)))
      hDWf hCWf hFactKind hCoeffsZero (s6_uci hm1F)
      (fun ts' m' hl hm' => hFail0 ms1 fs ts' m' hms1Len rfl hl (s6_uco hm'))
      (fun ts' mJ hl hmJ hC => hJend () mJ ⟨ts', hl, s6_uco hmJ, hC⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
